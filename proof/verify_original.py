"""Build the original Elizalde 6.2 proof on top of the checked elliptic grid."""

import argparse
import os
from pathlib import Path
import shutil
import subprocess

from verify_h3 import HERE, PROJECT, REDUCTION_BLOB, STATEMENT_BLOB, UPSTREAM, check_blob, local_modules


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--statement", required=True, type=Path)
    parser.add_argument("--reduction", required=True, type=Path)
    parser.add_argument("--elliptic-build", required=True, type=Path,
                        help="Output of run_elliptic_grid.py and finish_elliptic_certificate.py.")
    parser.add_argument("--build-dir", required=True, type=Path, help="A new, empty staging directory.")
    args = parser.parse_args()
    check_blob(args.statement, STATEMENT_BLOB)
    check_blob(args.reduction, REDUCTION_BLOB)
    grid = args.elliptic_build.resolve()
    if not (grid / "EllipticCertificate.olean").is_file():
        parser.error("Build the full elliptic grid and interpolation first.")
    stage = args.build_dir.resolve()
    stage.mkdir(parents=True, exist_ok=True)
    if any(stage.iterdir()):
        parser.error("Choose an empty build directory.")
    (stage / UPSTREAM.parent).mkdir()
    env = os.environ.copy()
    paths = [str(stage), str(grid)]
    if env.get("LEAN_PATH"):
        paths.append(env["LEAN_PATH"])
    packages = PROJECT / ".lake/packages"
    if packages.is_dir():
        paths.extend(str(p / ".lake/build/lib/lean") for p in packages.iterdir() if p.is_dir())
    env["LEAN_PATH"] = os.pathsep.join(paths)

    def compile_source(source, relative, strict=True):
        destination = stage / relative
        shutil.copyfile(source, destination)
        command = [args.lean, "-j1"]
        if strict:
            command.append("-DwarningAsError=true")
        command += ["-R", str(stage), "-o", str(destination.with_suffix(".olean")), str(destination)]
        print(f"Checking {relative}", flush=True)
        subprocess.run(command, cwd=stage, env=env, check=True)

    compile_source(args.statement, UPSTREAM, strict=False)
    compile_source(args.reduction, "RomechenkoR1.lean", strict=False)
    for name in local_modules("ElizaldeSolution"):
        filename = name + ".lean"
        source = HERE / filename
        if (grid / (name + ".olean")).is_file() and (grid / filename).is_file():
            if (grid / filename).read_bytes() != source.read_bytes():
                raise ValueError(f"Grid/source mismatch in {filename}. Rebuild the grid from this version.")
        else:
            compile_source(source, filename)
    audit = stage / "AuditOriginal.lean"
    audit.write_text("import ElizaldeSolution\n#print axioms Elizalde.official_operator\n"
                     "#print axioms Elizalde.solution\n", encoding="utf-8")
    result = subprocess.run([args.lean, "-j1", "-DwarningAsError=true", "-R", str(stage), str(audit)],
                            cwd=stage, env=env, capture_output=True, text=True, check=True)
    print(result.stdout, end="")
    for name in ("Elizalde.official_operator", "Elizalde.solution"):
        expected = f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        if expected not in result.stdout.splitlines():
            raise ValueError(f"Unexpected axiom report for {name}")


if __name__ == "__main__":
    main()
