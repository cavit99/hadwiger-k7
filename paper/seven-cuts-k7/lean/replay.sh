#!/usr/bin/env bash
# Standalone topological build and independent kernel replay for Paper 4
# (Section6Pilot.PaperFourMain + PaletteCriticalSixBound + PaletteBoundOnConnectedCut).
#
# Prerequisites:
#   1. Lean 4.35.0 via Elan (`lean-toolchain`).
#   2. The repository's Paper 2 Lean environment built once in
#      `../../k7-seven-connected-two-apex/lean` (or set PAPER2_LEAN_DIR).
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
DEFAULT_PAPER2_DIR="$SCRIPT_DIR/../../k7-seven-connected-two-apex/lean"
if [ -z "${PAPER2_LEAN_DIR:-}" ] && [ -d "$DEFAULT_PAPER2_DIR" ]; then
  PAPER2_LEAN_DIR="$(cd "$DEFAULT_PAPER2_DIR" && pwd)"
else
  PAPER2_LEAN_DIR="${PAPER2_LEAN_DIR:-$DEFAULT_PAPER2_DIR}"
fi
BUILD_DIR="${BUILD_DIR:-$SCRIPT_DIR/.build}"
mkdir -p "$BUILD_DIR"

if [ ! -d "$PAPER2_LEAN_DIR/.lake/build/lib/lean" ]; then
  echo "Missing built Paper 2 Lean environment at $PAPER2_LEAN_DIR/.lake/build/lib/lean" >&2
  echo "Clone https://github.com/cavit99/hadwiger-k7, build paper/k7-seven-connected-two-apex/lean once, and set PAPER2_LEAN_DIR." >&2
  exit 1
fi

LEAN_PATH="$BUILD_DIR:$PAPER2_LEAN_DIR/.lake/build/lib/lean"
for d in "$PAPER2_LEAN_DIR"/.lake/packages/*/.lake/build/lib/lean; do
  [ -d "$d" ] && LEAN_PATH="$LEAN_PATH:$d"
done
export LEAN_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"

cd "$SCRIPT_DIR"
python3 -B - <<'PY'
import os, re, subprocess
from pathlib import Path

root = Path(".")
build = Path(os.environ["BUILD_DIR"]) if "BUILD_DIR" in os.environ else Path(".build")
roots = [
    "Section6Pilot.PaperFourMain",
    "PaperFour.PaletteCriticalSixBound",
    "PaperFour.PaletteBoundOnConnectedCut",
]
imp_re = re.compile(r"^\s*(?:public\s+|private\s+)?import\s+([A-Za-z0-9_.]+)", re.M)

order, state = [], {}
def visit(mod):
    if state.get(mod) == 2:
        return
    if state.get(mod) == 1:
        raise RuntimeError(f"Import cycle at {mod}")
    rel = Path(*mod.split(".")).with_suffix(".lean")
    if not (root / rel).exists():
        return
    state[mod] = 1
    for dep in imp_re.findall((root / rel).read_text(encoding="utf-8")):
        visit(dep)
    state[mod] = 2
    order.append(mod)

for r in roots:
    visit(r)

print(f"Building {len(order)} modules with lean -j1 --trust=0 ...")
for i, mod in enumerate(order, 1):
    rel = Path(*mod.split(".")).with_suffix(".lean")
    olean = build / rel.with_suffix(".olean")
    olean.parent.mkdir(parents=True, exist_ok=True)
    if olean.exists() and olean.stat().st_mtime >= (root / rel).stat().st_mtime:
        continue
    if i == 1 or i % 100 == 0 or i == len(order):
        print(f"  [{i}/{len(order)}] {mod}", flush=True)
    subprocess.run(["lean", "-j1", "--trust=0", "-o", str(olean), str(rel)], check=True)
PY

echo "Running independent kernel replay: leanchecker --fresh -v Section6Pilot.PaperFourMain"
leanchecker --fresh -v Section6Pilot.PaperFourMain
echo "FRESH_PASS"
