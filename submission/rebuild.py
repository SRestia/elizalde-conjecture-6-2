"""Regenerate the OMA proof and compare its exact bytes with the checked submission."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="also save a copy of the verified result")
    args = parser.parse_args()
    submission = Path(__file__).resolve().parent
    receipt = json.loads((submission / "receipt.json").read_bytes())
    archived = submission / receipt["proof_file"]
    verdict = (submission / receipt["verdict_file"]).read_bytes()
    if sha256(verdict) != receipt["verdict_sha256"] or json.loads(verdict)["verdict"] != "accepted":
        raise SystemExit("The checker verdict does not match the receipt.")

    with tempfile.TemporaryDirectory() as directory:
        generated = Path(directory) / archived.name
        subprocess.run([
            sys.executable, str(submission.parent / "proof" / "bundle_proof.py"),
            "--overlay", str(submission / "compact-overlay"),
            "--source-dir", str(submission / "upstream"),
            "--operator-data-only", "--prune-only", "RomechenkoR1",
            "--dependencies", str(submission / "reduction-dependencies.tsv"),
            "--output", str(generated),
        ], check=True)
        data = generated.read_bytes()

    digest = sha256(data)
    if len(data) != receipt["bytes"] or digest != receipt["sha256"]:
        raise SystemExit(f"The rebuilt proof does not match the receipt. SHA-256 {digest}")
    if data != archived.read_bytes():
        raise SystemExit("The rebuilt proof differs from the archived proof.")
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_bytes(data)
    print(f"Identical to the checked submission. SHA-256 {digest}")


if __name__ == "__main__":
    main()
