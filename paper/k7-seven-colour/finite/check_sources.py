"""Compare the generated certificate and ten Lean sources without writing to them."""
import json
from pathlib import Path
import subprocess
import sys

import make_extensions
import make_terminal


def main():
    here = Path(__file__).resolve().parent
    lean = here.parent / "lean/SevenColour"
    certificate = subprocess.check_output([sys.executable, here / "generate_links.py"])
    if certificate != (here / "links44.json").read_bytes():
        sys.exit("Certificate mismatch")
    data = json.loads(certificate)
    expected = {"Terminal.lean": make_terminal.render(data)}
    for n in range(9):
        expected[f"Census{n}.lean"] = make_extensions.render(n, data)
    for name, source in expected.items():
        if source.encode() != (lean / name).read_bytes():
            sys.exit(f"Source mismatch in {name}")
    print("Reproduced links44.json and all 10 Lean source files.")


if __name__ == "__main__":
    main()
