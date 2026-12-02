"""Run independent nauty residue classes and retain one receipt per class."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess


def execute(args, order, residue):
    complete = order * (order - 1) // 2
    lower = max(0, complete - (5 * order - 15))
    upper = complete - (7 * order + 1) // 2
    if order == 9:
        lower = 0  # Record all five matching complements, even above the edge bound.
    stem = args.logs / f"n{order}-{residue}of{args.modulus}"
    generator = [args.geng, f"-D{order - 8}", str(order), f"{lower}:{upper}",
                 f"{residue}/{args.modulus}"]
    with stem.with_suffix(".geng").open("w") as errors, stem.with_suffix(".scan").open("w") as out:
        with subprocess.Popen(generator, stdout=subprocess.PIPE, stderr=errors) as generation:
            search = subprocess.run([args.binary, "complements", "1", str(args.timeout)],
                                    stdin=generation.stdout, stdout=out, stderr=errors)
            generation.stdout.close()
            if search.returncode:
                generation.terminate()
            assert generation.wait() == search.returncode == 0, generator
    generated = re.findall(r">Z (\d+) graphs generated", stem.with_suffix(".geng").read_text())
    rows = [line for line in stem.with_suffix(".scan").read_text().splitlines()
            if line.startswith("TOTAL ")]
    totals = [dict((key, int(value)) for key, value in
                   (entry.split("=") for entry in row.split()[3:])) for row in rows]
    assert all(row["degree"] == 0 and (order == 9 or row["density"] == 0)
               for row in totals), (generator, totals)
    counted = sum(sum(row.values()) for row in totals)
    assert len(generated) == 1 and counted == int(generated[0]), (generator, generated, counted)
    print(order, residue, args.modulus, counted, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("geng")
    parser.add_argument("binary")
    parser.add_argument("logs", type=Path)
    parser.add_argument("orders", type=int, nargs="+", choices=range(9, 15))
    parser.add_argument("--modulus", type=int, default=16)
    parser.add_argument("--residues", type=int, nargs="+")
    parser.add_argument("--workers", type=int, default=16)
    parser.add_argument("--timeout", type=int, default=60000)
    args = parser.parse_args()
    args.logs.mkdir(parents=True, exist_ok=True)
    residues = args.residues if args.residues is not None else range(args.modulus)
    assert len(set(residues)) == len(residues) and all(0 <= r < args.modulus for r in residues)
    tasks = [(n, residue) for n in args.orders for residue in residues]
    with ThreadPoolExecutor(max_workers=args.workers) as workers:
        list(workers.map(lambda task: execute(args, *task), tasks))


if __name__ == "__main__":
    main()
