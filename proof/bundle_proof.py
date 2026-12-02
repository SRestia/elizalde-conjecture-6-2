"""Assemble the Lean source graph of a Left to Solve proof into one UTF-8 file.

Use --inventory for a read-only source-size breakdown, or --dependencies for
the tab-separated output of proof_dependencies.lean. Always compile the exact
emitted text and run the official checker before treating it as a submission.
"""
import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path
import hashlib
import re
import sys

HERE = Path(__file__).resolve().parent
TARGET = "OMAStatements.S_arxiv_2002_12874"
NAMED = re.compile(r"^(?:(?:private|protected|noncomputable|local|scoped)\s+)*(?:theorem|lemma|def|abbrev|structure|class|inductive|instance)\s+([\w.][\w.'?!]*)")
DECL = re.compile(r"^(?:(?:private|protected|noncomputable|local|scoped)\s+)*(?:theorem|lemma|def|abbrev|structure|class|inductive|instance|example)\b")
OPTIONS = {"maxRecDepth", "maxHeartbeats", "synthInstance.maxHeartbeats", "synthInstance.maxSize"}
IMPORT = re.compile(r"^\s*(?:public\s+)?import\s+(.+)$")
OPTION = re.compile(r"^set_option\s+(\S+)\s+(\S+?)(\s+in)?\s*$")
PUNCTUATION = re.compile(r"(?<=\d), +(?=-?\d)")


def strip_comments(src):
    """Keep newlines and token boundaries, including within nested comments."""
    out = []
    i = depth = 0
    while i < len(src):
        if not depth and src[i] in '"«':
            stop = '"' if src[i] == '"' else "»"
            j = i + 1
            while j < len(src) and src[j] != stop:
                j += 2 if stop == '"' and src[j] == "\\" else 1
            if j == len(src):
                raise ValueError("unterminated quoted token")
            out.append(src[i:j + 1])
            i = j + 1
        elif src.startswith("/-", i):
            depth += 1
            out.append(" ")
            i += 2
        elif depth and src.startswith("-/", i):
            depth -= 1
            i += 2
        elif not depth and src.startswith("--", i):
            j = src.find("\n", i)
            i = len(src) if j < 0 else j
        else:
            if not depth or src[i] == "\n":
                out.append(src[i])
            i += 1
    if depth:
        raise ValueError("unterminated block comment")
    return "".join(out)


@dataclass
class Source:
    name: str
    path: Path
    code: list
    imports: list


def graph(dirs, roots):
    ordered = {}
    active = set()
    ext = set()
    def visit(module):
        if module == "Batteries.Tactic.OpenPrivate":
            return  # the single cross-module reference is resolved explicitly below
        if module == TARGET or module == "Mathlib" or module.startswith("Mathlib."):
            ext.add(module)
            return
        if module in ordered:
            return
        if module in active:
            raise ValueError(f"cyclic import {module}")
        rel = Path(*module.split(".")).with_suffix(".lean")
        path = next((d / rel for d in dirs if (d / rel).is_file()), None)
        if not path:
            raise ValueError(f"missing source {module}, supply --source-dir")
        active.add(module)
        raw = path.read_bytes()
        if module == "RomechenkoR1":
            blob = hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()
            if blob != "68abbda1050206ad56acd09b23c6fe162e192264":
                raise ValueError(f"unexpected upstream reduction blob {blob}")
        lines = strip_comments(raw.decode("utf-8-sig")).splitlines()
        imports = []
        for line in lines:
            m = IMPORT.match(line)
            if m:
                imports.extend(m.group(1).split())
        for dep in imports:
            visit(dep)
        active.remove(module)
        ordered[module] = Source(module, path, lines, imports)
    for root in roots:
        visit(root)
    return ordered, ext


def records(path):
    used = defaultdict(set)
    spans = defaultdict(set)
    for line in path.read_text(encoding="utf8").splitlines():
        module, name, start, end = line.split("\t")
        used[module].add(name)
        if int(start):
            spans[module].add((int(start), int(end)))
    return used, spans


def spans_of(lines):
    """Each unindented Lean command includes its following indented clauses."""
    starts = [i for i, line in enumerate(lines) if line.strip() and not line[0].isspace()]
    for i, j in zip(starts, starts[1:] + [len(lines)]):
        yield i, j, lines[i].strip()


def privates(lines):
    ns = []
    result = set()
    for _, _, head in spans_of(lines):
        if head.startswith("namespace "):
            ns.append(head.split()[1])
        elif head == "section" or head.startswith(("section ", "noncomputable section")):
            ns.append("")
        elif head == "end" or head.startswith("end "):
            if ns:
                ns.pop()
        elif head.startswith("private ") and (m := NAMED.match(head)):
            result.add((".".join(x for x in ns if x), m.group(1)))
    return result


def module_body(source, duplicates, used, ranges):
    base = source.code
    renamed = {n:f"{source.name.replace('.', '_')}_{n}" for ns,n in privates(base) if (ns,n) in duplicates}
    def rename(s):
        for n, v in renamed.items():
            s = re.sub(r"(?<![\w.'])"+re.escape(n)+r"(?![\w'])", v, s)
        return s
    body = []
    scopes = []
    ns = []
    global_options = {}
    pending = []
    shorthand = False
    for lo, hi, head in spans_of(base):
        chunk = "\n".join(x.rstrip() for x in base[lo:hi] if x.strip())
        if IMPORT.match(head) or head.startswith("#print "):
            continue
        if head.startswith("local notation "):
            if source.name != "TwoPunctures" or head != 'local notation "P" => Parts ι w p q':
                raise ValueError(f"implement notation explicitly: {source.name}:{lo+1} {head}")
            shorthand = True
            continue
        if shorthand:
            chunk = re.sub(r"\bP\b", "(Parts ι w p q)", chunk)
        if head == "attribute [local instance] laurentCharZero":
            chunk = "local instance (k : Type*) [Field k] [CharZero k] : CharZero (LaurentSeries k) := laurentCharZero k"
        elif head.startswith("attribute "):
            raise ValueError(f"unhandled attribute {source.name}:{lo+1}: {head}")
        if opt := OPTION.match(head):
            option, value, local = opt.groups()
            if option.startswith("linter."):
                continue
            if option not in OPTIONS or not value.isdigit():
                raise ValueError(f"unsupported option {head}")
            if local:
                pending.append(head)
            else:
                global_options[option] = value
            continue
        if head == "open private excludes_algebraic from RomechenkoR1 in" and source.name == "Nonalgebraic":
            pending.append("open OMA.R_arxiv_2002_12874_R1 in")
            continue
        if head.startswith(("omit ", "include ", "open private ", "@[")) and head.endswith(" in"):
            pending.append(chunk)
            continue
        if head.startswith("@[") and head.endswith("]"):
            pending.append(chunk)
            continue
        if head.startswith("namespace "):
            ns.append(head.split()[1])
            scopes.append("namespace")
        elif head == "section" or head.startswith(("section ", "noncomputable section")):
            scopes.append("section")
            ns.append("")
        elif head=="end" or head.startswith("end "):
            if not scopes:
                raise ValueError(f"unexpected end in {source.name}:{lo+1}")
            scopes.pop()
            ns.pop()
        elif DECL.match(head):
            match = NAMED.match(head)
            full = ".".join([*(n for n in ns if n),match.group(1)]) if match else ""
            keep = used is None or not match or "instance" in head.split()[:3]
            if not keep:
                keep = any(n == full or n.startswith(full + ".") for n in used)
                keep = keep or any(lo+1 <= x <= hi for x,_ in ranges)
            if not keep:
                pending.clear()
                continue
            body.extend(f"set_option {k} {v} in" for k,v in global_options.items())
        body.extend(rename(x) for x in pending)
        pending.clear()
        body.append(rename(PUNCTUATION.sub(",",chunk)))
    if pending:
        raise ValueError(f"dangling command prefix in {source.name}")
    body += ["end"]*len(scopes)
    return "section\n"+"\n".join(body)+"\nend\n"


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--source-dir", type=Path, action="append", default=[], help="fallback for generated modules")
    ap.add_argument("--overlay", type=Path, action="append", default=[], help="prefer an independently verified replacement module")
    ap.add_argument("--root", action="append", default=[])
    ap.add_argument("--dependencies", type=Path)
    ap.add_argument("--prune-only", action="append", default=[], help="restrict semantic pruning to these source modules")
    ap.add_argument("--keep-module", action="append", default=[], help="include an unprofiled or deliberately changed module verbatim")
    ap.add_argument("--write-modules", type=Path)
    ap.add_argument("--line-map", type=Path, help="save the output line range and source path of each module")
    ap.add_argument("--operator-data-only", action="store_true", help="for the compact certificate, retain only the common operator from EllipticData")
    ap.add_argument("--inventory", action="store_true")
    ap.add_argument("--output", type=Path)
    args=ap.parse_args()
    roots=args.root or ["ElizaldeSolution"]
    modules,ext=graph([*args.overlay,HERE,*args.source_dir],roots)
    if args.operator_data_only:
        if "PackedEllipticPhysical" not in modules or "EllipticCertificate" in modules:
            raise ValueError("operator-only data requires the compact certificate graph")
        src=modules["EllipticData"]
        src.code=[line for line in src.code if line.startswith(("namespace ","end ","def operator"))]
    if args.write_modules:
        args.write_modules.write_text("".join(m+"\n" for m in modules),encoding="utf8")
    termdata=records(args.dependencies) if args.dependencies else None
    collisions=Counter(p for src in modules.values() for p in privates(src.code))
    dup={p for p,k in collisions.items() if k>1}
    imports="\n".join("import "+x for x in [TARGET,*sorted(ext-{TARGET})])+"\n"
    out=[imports, "-- Candidate differential operator and analytic exclusion lemma from Left to Solve PR 157354."]
    sizes={}
    mappings=[]
    next_line=1+sum(s.count("\n")+1 for s in out)
    for name,src in modules.items():
        changed = any(src.path.resolve().is_relative_to(o.resolve()) for o in args.overlay)
        profiled = termdata and name in termdata[0] and name not in args.keep_module and not changed
        if args.prune_only and name not in args.prune_only:
            profiled=False
        used,ranges = (termdata[0][name],termdata[1][name]) if profiled else (None,set())
        body=module_body(src,dup,used,ranges)
        sizes[name]=len(body.encode())
        out.append(body)
        mappings.append(f"{next_line}\t{next_line+body.count(chr(10))-1}\t{name}\t{src.path}")
        next_line+=body.count("\n")+1
    if args.line_map:
        args.line_map.write_text("\n".join(mappings)+"\n",encoding="utf8")
    if roots == ["ElizaldeSolution"]:
        out.append("theorem OMA.solution : type_of% @OMA.S_arxiv_2002_12874.main := Elizalde.solution\n")
    raw="\n".join(out).encode()
    print(f"{len(modules)} modules, {len(raw):,} UTF-8 bytes, platform cap {512*1024:,}")
    if args.inventory:
        for name,size in sorted(sizes.items(),key=lambda t:-t[1]):
            print(f"{size:9d}  {name}")
    if args.output:
        args.output.parent.mkdir(parents=True,exist_ok=True)
        args.output.write_bytes(raw)
        print(args.output)
    if not args.output and not args.inventory and not args.write_modules:
        ap.error("choose --output, --inventory or --write-modules")


if __name__=="__main__":
    try:
        main()
    except ValueError as error:
        sys.exit(str(error))
