"""Kernel-check the elementary residue proof from its twelve local Lean sources."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
WORKSPACE = HERE.parent.parent
MODULES = (
    "ElementaryPacking", "ElementaryCircuit", "ElementaryData", "ElementaryRadical",
    "EllipticData", "ElementaryQ", "ElementaryQCheck", "ElementaryTrace", "KernelConic",
    "ElementaryConnection", "ElementaryPole", "ElementaryOriginal",
)
THEOREMS = (
    "Elizalde.Elementary.rationalTrace_annihilated",
    "Elizalde.ElementaryQ.original_moving_residue",
    "Elizalde.ElementaryQ.moving_residue",
    "Elizalde.ElementaryQ.elementary_annihilated",
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    local_lean = WORKSPACE / ".oma/lean-4.33.1-windows/bin/lean.exe"
    parser.add_argument("--lean", default=str(local_lean) if local_lean.exists() else "lean")
    args = parser.parse_args()
    packages = WORKSPACE / ".oma/formal-conjectures/.lake/packages"
    with tempfile.TemporaryDirectory(prefix="dyck-elementary-") as tmp:
        stage = Path(tmp)
        paths = [str(stage)]
        if os.environ.get("LEAN_PATH"):
            paths.extend(os.environ["LEAN_PATH"].split(os.pathsep))
        if packages.is_dir():
            paths.extend(str(d / ".lake/build/lib/lean") for d in packages.iterdir() if d.is_dir())
        env = {**os.environ, "LEAN_PATH": os.pathsep.join(paths)}
        command = [args.lean, "-DwarningAsError=true", "-R", str(stage)]
        for name in MODULES:
            src = stage / f"{name}.lean"
            shutil.copyfile(HERE / src.name, src)
            print(f"Checking {name}", flush=True)
            subprocess.run([*command, "-o", str(src.with_suffix(".olean")), str(src)], cwd=stage, env=env, check=True)
        audit = stage / "ElementaryAudit.lean"
        audit.write_text("import ElementaryOriginal\n" + "".join(
            f"#print axioms {name}\n" for name in THEOREMS), encoding="utf-8")
        result = subprocess.run([*command, str(audit)], cwd=stage, env=env, check=True,
                                capture_output=True, text=True)
        print(result.stdout, end="")
        for name in THEOREMS:
            line = f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            if line not in result.stdout.splitlines():
                raise ValueError(f"Unexpected kernel axiom audit for {name}")


if __name__ == "__main__":
    main()
