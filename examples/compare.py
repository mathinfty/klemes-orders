"""Exact comparisons of the Klemeš orders on nonnegative rational vectors.

    python examples/compare.py 15 2 2 --to 9 9 1
    python examples/compare.py 6 6 1 --to 9 2 2
    python examples/compare.py 1/2 0.3 --to 4/5 1/5

This implementation mirrors the criterion in KL.Rational.check_iff_FOrder.
The formal decision procedure and its correctness proof are in KlemesOrders.lean.
"""
import argparse
from fractions import Fraction as Q
from math import prod


def check(x, y):
    """Return (verdict, explanation). All arithmetic is exact."""
    x, y = (tuple(Q(v) for v in w) for w in (x, y))
    if any(v < 0 for v in x+y):
        raise ValueError("Every entry must be nonnegative.")
    sx, sy = sum(x), sum(y)
    if sx > sy:
        return False, f"total mass {sx} > {sy}"
    xp = tuple(v for v in x if v)
    yp = tuple(v for v in y if v)
    if len(xp) > len(yp):
        return False, f"positive support size {len(xp)} > {len(yp)}"
    if len(xp) == len(yp) and prod(xp) > prod(yp):
        return False, f"positive product {prod(xp)} > {prod(yp)}"
    cuts = sorted({Q(0), *xp, *yp})
    examined = 0
    for lo, hi in zip(cuts, cuts[1:]):
        a = tuple(v for v in xp if lo < v)
        b = tuple(v for v in yp if lo < v)
        d = len(a) - len(b)
        if d <= 0:
            continue
        t = (sy - sum(b) - sx + sum(a)) / Q(d)
        if not (lo < t <= hi):
            continue
        examined += 1
        ratio = prod(a, start=Q(1)) / prod(b, start=Q(1))
        if t**d < ratio:
            return False, (f"threshold t={t} in ({lo},{hi}], "
                           f"t^{d}={t**d} < product ratio {ratio}")
    return True, f"boundary tests and {examined} interior tests passed"


def main():
    ap = argparse.ArgumentParser(description="Compare x with y in the Klemeš order.")
    ap.add_argument("x", nargs="*")
    ap.add_argument("--to", required=True, nargs="*", dest="y")
    args = ap.parse_args()
    try:
        ok, reason = check(args.x, args.y)
    except (ValueError, ZeroDivisionError) as e:
        ap.error(str(e))
    print(("YES" if ok else "NO") + "   " + reason)


if __name__ == "__main__":
    main()
