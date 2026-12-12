"""Prepare only the locked Lean dependencies used by this verification."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
MANIFEST = "a5aeba8d6d14babefd4a6ad94b5ec0e929f33f35e7aa52a138ae5dff39188670"
MODULES = [
    "Mathlib.Algebra.Order.BigOperators.Group.Finset",
    "Mathlib.Combinatorics.SimpleGraph.Basic",
    "Mathlib.Combinatorics.SimpleGraph.Coloring",
    "Mathlib.Combinatorics.SimpleGraph.DegreeSum",
    "Mathlib.Combinatorics.SimpleGraph.DeleteEdges",
    "Mathlib.Combinatorics.Hall.Finite",
    "Mathlib.Data.Finset.Sum",
    "Mathlib.Tactic.NormNum",
]


def git(path, *args):
    return subprocess.check_output(["git", "-C", path, *args], text=True).strip()


def prepare(entry, packages):
    name, rev, url = (entry[k] for k in ("name", "rev", "url"))
    folder = packages / name
    print("Preparing", name, rev, flush=True)
    if not folder.exists():
        with tempfile.TemporaryDirectory(dir=packages) as tmp:
            repo = Path(tmp) / name
            repo.mkdir()
            git(repo, "init", "-q")
            git(repo, "remote", "add", "origin", url)
            ref = rev
            if name == "proofwidgets":
                # Lake uses this tag to identify the binary release.
                tag = "refs/tags/" + entry["inputRev"]
                ref = tag + ":" + tag
            git(repo, "fetch", "--quiet", "--depth=1", "origin", ref)
            git(repo, "checkout", "--quiet", "--detach", rev)
            repo.rename(folder)
    if (not (folder / ".git").exists() or git(folder, "rev-parse", "HEAD") != rev
            or git(folder, "remote", "get-url", "origin") != url):
        sys.exit("Use a fresh extraction. The existing package does not match the lock: " + name)


def main():
    os.chdir(ROOT)
    for tool in ("git", "curl", "lake", "lean"):
        if not shutil.which(tool):
            sys.exit("Missing " + tool + " on PATH. See the verification guide.")
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if "version 4.19.0," not in version:
        sys.exit("Expected Lean 4.19.0. Check the lean-toolchain file and any local overrides.")
    data = (ROOT / "lake-manifest.json").read_bytes()
    if hashlib.sha256(data).hexdigest() != MANIFEST:
        sys.exit("Unexpected lake-manifest.json. Re-extract from the archive.")
    packages = ROOT / ".lake/packages"
    packages.mkdir(parents=True, exist_ok=True)
    for entry in json.loads(data)["packages"]:
        prepare(entry, packages)
    # Run Mathlib's cache program through Lean, avoiding a native cache executable.
    env = dict(os.environ, LEAN_NUM_THREADS="2")
    subprocess.run(["lake", "build", "+Cache.Requests:olean"], env=env, check=True)
    subprocess.run(["lake", "env", "lean", "--run", ".lake/packages/mathlib/Cache/Main.lean",
                    "get", *MODULES], env=env, check=True)
    if (ROOT / "lake-manifest.json").read_bytes() != data:
        sys.exit("Lake changed the dependency lock. Check the toolchain and the extracted files.")
    print("Dependencies ready. Run python3 verify.py here.")


if __name__ == "__main__":
    main()
