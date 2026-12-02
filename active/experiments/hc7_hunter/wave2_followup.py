#!/usr/bin/env python3
"""Prepare uniquely labelled pending instances for bounded Wave 2 replay."""

import argparse
from collections import defaultdict
from pathlib import Path
from shutil import copyfile

from verify_certificates import graph_from, graph_key, planar_embedding


def prepare(run, out):
    out.mkdir()
    groups = defaultdict(list)
    for path in sorted(run.glob("pending_*.graph")):
        with path.open() as stream:
            key = graph_key(graph_from(stream)), stream.read()
        groups[key].append(path)
    with (out / "weights.txt").open("w") as report:
        for paths in groups.values():
            source = paths[0]
            copyfile(source, out / source.name)
            print(source.stem, len(paths), file=report)
    print(f"{sum(map(len, groups.values()))} pending evaluations, {len(groups)} labelled instances")


def prepare_locks(run):
    count = 0
    for path in sorted(run.glob("locks_*.txt")):
        with path.open() as stream:
            index = 0
            for line in stream:
                assert line.startswith("lock ")
                # Use graph_from and planar_embedding to consume this record.
                adj = graph_from(stream)
                planar_embedding(stream, adj)
                for _ in range(2):
                    x, y, codegree, verdict, _, *_ = next(stream).split()
                    if verdict != "0":
                        continue
                    pending = run / f"{path.stem}_{index}_{codegree}.pending"
                    with pending.open("w") as out:
                        print(len(adj), sum(map(len, adj)) // 2, file=out)
                        for v, row in enumerate(adj):
                            for u in sorted(row):
                                if u < v:
                                    print(u, v, file=out)
                        print(x, y, file=out)
                    count += 1
                index += 1
    print(f"{count} pending lock tests")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path)
    parser.add_argument("out", type=Path, nargs="?")
    args = parser.parse_args()
    if args.out:
        prepare(args.run, args.out)
    else:
        prepare_locks(args.run)


if __name__ == "__main__":
    main()
