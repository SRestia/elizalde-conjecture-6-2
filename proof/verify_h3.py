"""Build the unchanged upstream statement, all of PR 157354, and its H3 proof."""

import argparse
from contextlib import nullcontext
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
WORKSPACE = HERE.parent.parent
PROJECT = WORKSPACE / ".oma" / "formal-conjectures"
UPSTREAM = Path("OMAStatements/S_arxiv_2002_12874.lean")
STATEMENT_BLOB = "be9a8396ab57fbc72fb551302fb71d5aaf750704"
REDUCTION_BLOB = "68abbda1050206ad56acd09b23c6fe162e192264"


def check_blob(path, expected):
    contents = path.read_bytes()
    header = f"blob {len(contents)}\0".encode("ascii")
    actual = hashlib.sha1(header + contents).hexdigest()
    if actual != expected:
        raise ValueError(f"{path}: expected Git blob {expected}, got {actual}")


def local_modules(root):
    """Return the source dependencies of a local proof module in build order."""
    ordered = []
    active = set()

    def visit(name):
        if name in ordered:
            return
        if name in active:
            raise ValueError(f"Cyclic Lean imports at {name}")
        active.add(name)
        for line in (HERE / f"{name}.lean").read_text(encoding="utf-8").splitlines():
            words = line.split()
            if words[:1] == ["import"]:
                for module in words[1:]:
                    if (HERE / f"{module}.lean").is_file():
                        visit(module)
        active.remove(name)
        ordered.append(name)

    visit(root)
    return ordered


def main(claim="H3"):
    if claim not in ("H2", "H3"):
        raise ValueError(f"Unknown upstream hypothesis {claim}")
    root_module = "Nonalgebraic" if claim == "H2" else "MarkedH3"
    parser = argparse.ArgumentParser(description=f"Kernel-check upstream {claim} with its original type.")
    default_lean = WORKSPACE / ".oma/lean-4.33.1-windows/bin/lean.exe"
    parser.add_argument("--lean", default=str(default_lean) if default_lean.exists() else "lean")
    parser.add_argument("--statement", type=Path, default=PROJECT / ".lake/build/lib/lean" / UPSTREAM)
    parser.add_argument("--reduction", type=Path, default=WORKSPACE / ".oma/tmp/dyck-pr157354.lean")
    parser.add_argument("--build-dir", type=Path, help="Keep the sources and compiled modules in a new directory.")
    args = parser.parse_args()
    check_blob(args.statement, STATEMENT_BLOB)
    check_blob(args.reduction, REDUCTION_BLOB)
    if args.build_dir:
        args.build_dir.mkdir(parents=True)
        build = nullcontext(args.build_dir.resolve())
    else:
        build = tempfile.TemporaryDirectory(prefix=f"dyck-{claim.lower()}-")
    with build as directory:
        stage = Path(directory)
        (stage / UPSTREAM.parent).mkdir()
        shutil.copyfile(args.statement, stage / UPSTREAM)
        shutil.copyfile(args.reduction, stage / "RomechenkoR1.lean")
        modules = local_modules(root_module)
        for name in modules:
            shutil.copyfile(HERE / f"{name}.lean", stage / f"{name}.lean")
        env = os.environ.copy()
        packages = PROJECT / ".lake/packages"
        paths = [str(stage)]
        if env.get("LEAN_PATH"):
            paths += env["LEAN_PATH"].split(os.pathsep)
        if packages.is_dir():
            paths.extend(str(p / ".lake/build/lib/lean") for p in packages.iterdir() if p.is_dir())
        env["LEAN_PATH"] = os.pathsep.join(paths)

        def compile_module(path, strict=True):
            arguments = [args.lean]
            if strict:
                arguments.append("-DwarningAsError=true")
            arguments += ["-R", str(stage), "-o", str(path.with_suffix(".olean")), str(path)]
            print(f"Checking {path.name}", flush=True)
            subprocess.run(arguments, env=env, cwd=stage, check=True)

        # The official file itself contains the site's conjecture placeholder.
        # The final axiom audit checks that the proof does not use it.
        compile_module(stage / UPSTREAM, strict=False)
        compile_module(stage / "RomechenkoR1.lean", strict=False)
        for name in modules:
            compile_module(stage / f"{name}.lean")
        audit = stage / f"Audit{claim}.lean"
        declarations = [f"OMA.R_arxiv_2002_12874_R1.verified{claim}"]
        if claim == "H2":
            declarations.append("Elizalde.Marked.nonalgebraic")
        audit.write_text(
            f"import RomechenkoR1\nimport {root_module}\n"
            "namespace OMA.R_arxiv_2002_12874_R1\n"
            f"theorem verified{claim} : {claim} := Elizalde.Marked.{claim.lower()}\n"
            "end OMA.R_arxiv_2002_12874_R1\n"
            + "".join(f"#print axioms {name}\n" for name in declarations),
            encoding="utf-8",
        )
        result = subprocess.run(
            [args.lean, "-DwarningAsError=true", "-R", str(stage), str(audit)],
            env=env, cwd=stage, text=True, capture_output=True, check=True,
        )
        print(result.stdout, end="")
        axioms = "[propext, Classical.choice, Quot.sound]"
        for name in declarations:
            expected = f"'{name}' depends on axioms: {axioms}"
            if expected not in result.stdout.splitlines():
                raise ValueError(f"Missing kernel axiom report for {name}:\n{result.stdout}")


if __name__ == "__main__":
    main()
