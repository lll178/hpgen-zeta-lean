"""Check the exact bytes of an unpacked HPGen research package.
The digest list is an integrity check, not an authentication mechanism.
"""
from hashlib import sha256
from pathlib import Path
import json
import subprocess
import sys

root = Path(__file__).resolve().parent


def check(name, want):
    f = (root / name).resolve()
    if root not in f.parents or not f.is_file():
        raise SystemExit("File missing or outside package: " + str(name))
    got = sha256(f.read_bytes()).hexdigest()
    if got != want:
        raise SystemExit("Hash mismatch: " + str(name))


def run(script, *args):
    subprocess.run([sys.executable, "-B", script, *args], cwd=root, check=True)


if __name__ == "__main__":
    listing = (root / "SHA256SUMS").read_text(encoding="ascii").splitlines()
    for line in listing:
        digest, path = line.split("  ", 1)
        check(path, digest)
    logs = Path("reproduction/records/release-check")
    manifest = json.loads((root / logs / "run.json").read_text(encoding="utf-8"))
    for f, h in manifest["input_sha256"].items():
        check(f, h)
    for f, h in manifest["log_sha256"].items():
        check(logs / f, h)
    print("Verified files:", len(listing), "| release source and log digests match.", flush=True)
    run("reproduction/reproduce.py", "verify")
    run("reproduction/compare_models.py")
    print("Source checks complete. For Lean compilation follow REPRODUCE.en.md.")

