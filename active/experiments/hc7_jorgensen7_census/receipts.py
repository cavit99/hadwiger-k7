"""Check terminal campaign receipts and print the finite-count tables."""

import argparse
from collections import Counter
from pathlib import Path
import re


OUTCOMES = ("degree", "density", "minor", "lowconn", "apex", "candidate", "unknown")


def rows(path):
    totals = {}
    for line in path.read_text().splitlines():
        if not line.startswith("TOTAL "):
            continue
        _, group, degree, *counts = line.split()
        assert (group, degree) not in totals
        result = Counter({name: int(value) for name, value in (part.split("=") for part in counts)})
        assert tuple(result) == OUTCOMES
        totals[group, degree] = result
    return totals


def total(tables):
    combined = Counter()
    for row in tables:
        combined.update(row)
    return combined


def small(directory, orders, modulus):
    for n in orders:
        outcomes = Counter()
        pruned = 0
        visited = 0
        for r in range(modulus):
            stem = directory / f"n{n}-{r}of{modulus}"
            output_log = stem.with_suffix(".geng").read_text()
            generated, = re.findall(r">Z (\d+) graphs generated", output_log)
            count = total(rows(stem.with_suffix(".scan")).values())
            assert int(generated) == sum(count.values())
            assert count["degree"] == 0 and (n == 9 or count["density"] == 0)
            last_level = re.findall(fr"PRUNE order={n} visited=(\d+) rejected=(\d+)", output_log)
            if last_level:
                seen, excluded = map(int, last_level[0])
                assert seen == excluded + int(generated)
                visited += seen
                pruned += excluded
            outcomes.update(count)
        print(n, sum(outcomes.values()), visited, pruned, *(outcomes[k] for k in OUTCOMES))


def campaigns(directory):
    for name in ("cyclic", "cayley", "named", "planar", "surface", "cuts", "anneal"):
        table = rows(directory / f"{name}.log")
        assert table
        all_inputs = total(table.values())
        high = total(counts for (_, degree), counts in table.items() if degree == "degree8+")
        print(name, sum(all_inputs.values()), *(all_inputs[k] for k in OUTCOMES), "degree8+",
              sum(high.values()), *(high[k] for k in OUTCOMES))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--modulus", default=16, type=int)
    args = parser.parse_args()
    print("order exported final_callbacks final_prunes", *OUTCOMES)
    small(args.directory / "stock", range(9, 13), args.modulus)
    small(args.directory / "pruned", range(12, 15), args.modulus)
    print("campaign inputs", *OUTCOMES)
    campaigns(args.directory)


if __name__ == "__main__":
    main()
