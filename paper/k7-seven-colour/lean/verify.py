"""Compile the 114 modules for SevenColour.Audit from source in a fresh directory."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
TARGET = "SevenColour.Audit"
AXIOMS = "'SevenColour.seven_colourable' depends on axioms: [propext, Classical.choice, Quot.sound]"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean 4.19.0 executable")
    parser.add_argument("--packages", type=Path, default=HERE / ".lake/packages",
                        help="Existing Lake packages directory at the locked revisions")
    args = parser.parse_args()
    deps = args.packages.resolve()
    os.chdir(HERE)
    version = subprocess.check_output([args.lean, "--version"], text=True).strip()
    print(version, flush=True)
    if "version 4.19.0," not in version:
        sys.exit("Expected Lean 4.19.0")
    manifest = (HERE / "lake-manifest.json").read_bytes()
    paths = []
    for entry in json.loads(manifest)["packages"]:
        repo = deps / entry["name"]
        if not (repo / ".git").exists():
            sys.exit("Missing dependency " + entry["name"] + ". See the cache instructions in README.md.")
        rev = subprocess.check_output(["git", "-C", repo, "rev-parse", "HEAD"], text=True).strip()
        if rev != entry["rev"]:
            sys.exit("Revision mismatch for " + entry["name"] + ": " + rev)
        paths.append(repo / ".lake/build/lib/lean")
    hall = (deps / "mathlib/Mathlib/Combinatorics/Hall/Finite.lean").read_bytes()
    if hashlib.sha256(hall).hexdigest() != "9cc20c593653b25aac64e2085d1311e3b0c042b51ad02d984527962785c4583f":
        sys.exit("The Mathlib Hall source differs from the pinned file.")

    with tempfile.TemporaryDirectory(prefix="seven-colour-") as folder:
        build_dir = Path(folder)
        (build_dir / "SevenColourHall.lean").write_bytes(hall)
        env = dict(os.environ, LEAN_NUM_THREADS="1",
                   LEAN_PATH=os.pathsep.join(map(str, [build_dir] + paths)))
        checked = {}

        def build(name):
            if name in checked:
                return checked[name]
            base = build_dir if name == "SevenColourHall" else HERE
            rel = Path(*name.split("."))
            src = rel.with_suffix(".lean")
            data = (base / src).read_bytes()
            digest = hashlib.sha256(version.encode() + manifest + data)
            for dep in re.findall(r"^import\s+([\w.]+)", data.decode("utf-8"), re.M):
                if dep.split(".")[0] in {"C21", "SevenColour", "SevenColourHall"}:
                    digest.update(build(dep).encode())
            out = build_dir / rel.with_suffix(".olean")
            out.parent.mkdir(exist_ok=True, parents=True)
            print("Checking", name, flush=True)
            result = subprocess.run([args.lean, "-j1", "-o", out, src],
                                    cwd=base, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, encoding="utf-8")
            print(result.stdout, end="", flush=True)
            if result.returncode or not out.is_file():
                sys.exit("Lean failed for " + name)
            if name == TARGET and AXIOMS not in result.stdout.splitlines():
                sys.exit("Unexpected axiom report for SevenColour.seven_colourable")
            checked[name] = digest.hexdigest()
            return checked[name]

        stamp = build(TARGET)
        if len(checked) != 114:
            sys.exit("Unexpected dependency count: " + str(len(checked)))
        print("Dependency closure:", len(checked), "modules")
        print(TARGET, stamp)


if __name__ == "__main__":
    main()
