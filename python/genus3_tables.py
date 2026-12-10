"""Combine hyperelliptic and plane quartic trace fibers with independent mass checks."""

import argparse
import csv
from pathlib import Path
from math import isqrt


def rows(path):
    with path.open() as f:
        return [{k: int(v) for k, v in r.items()} for r in csv.DictReader(f)]


def combine(folder, fields, dest):
    with dest.open("w") as out:
        out.write(
            "q,trace,rational_points,hyperelliptic_classes,plane_quartic_classes,all_genus3_classes\n"
        )
        for q in fields:
            h = rows(folder / f"octic-{q}.csv")
            f = rows(folder / f"quartic-{q}.csv")
            assert all(r["field"] == q for r in h + f)
            pgl2 = q * (q * q - 1)
            pgl3 = (q**3 - 1) * (q**3 - q) * (q**3 - q * q) // (q - 1)
            assert sum(r["normalized_models"] for r in h) == 2 * pgl2 * q**5
            assert sum(r["smooth_projective_models"] for r in f) == pgl3 * (q**6 + 1)
            assert sum(r["all_projective_models"] for r in f) == (q**15 - 1) // (q - 1)
            hyp = {r["trace"]: r["classes"] for r in h}
            plane = {r["trace"]: r["smooth_classes"] for r in f if r["smooth_classes"]}
            assert all(hyp.get(-a) == v for a, v in hyp.items())
            assert all(abs(a) <= isqrt(36 * q) for a in set(hyp) | set(plane))
            for count in range(max(0, q + 1 - isqrt(36 * q)), q + 2 + isqrt(36 * q)):
                a = q + 1 - count
                u, v = hyp.get(a, 0), plane.get(a, 0)
                out.write(f"{q},{a},{count},{u},{v},{u + v}\n")
            print(
                f"F{q}: hyperelliptic {sum(hyp.values())}, plane {sum(plane.values())}, total {sum(hyp.values()) + sum(plane.values())}"
            )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("fields", nargs="+", type=int)
    a = p.parse_args()
    combine(a.directory, a.fields, a.output)
