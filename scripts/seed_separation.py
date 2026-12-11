#!/usr/bin/env python3
"""How multiplicatively separated can the nine entry squares of a 3x3
orthogonality-type integer matrix be?

Motivation.  A sufficient condition for the distinct-product condition of the
3^k family is *scale separation*: order the seeds so that every ratio of two
distinct entry squares of seed i exceeds the product of the total spreads
(max/min) of the earlier seeds.  Then a relation prod (s_i/t_i) = 1 is
impossible, because the largest-index nontrivial factor cannot be cancelled.

That criterion needs seeds whose nine entry squares are pairwise separated by a
large factor.  This script measures the largest achievable minimal pairwise
ratio over the quaternion-parametrised seeds in boxes of increasing size.
"""
import sys
from fractions import Fraction
from quaternion_seeds import seeds

print("box  usable seeds  max over seeds of (min pairwise ratio of entry squares)")
for box in (8, 12, 16, 20, 24, 28):
    sd = seeds(box)
    best = (Fraction(0), None)
    n = 0
    for g, M in sd:
        sq = sorted(v * v for r in M for v in r)
        if len(set(sq)) < 9 or sq[0] == 0:
            continue
        n += 1
        mr = min(Fraction(sq[i + 1], sq[i]) for i in range(8))
        if mr > best[0]:
            best = (mr, (g, M))
    print("%3d  %12d  %.4f   %s" % (box, n, float(best[0]), best[1]))
    sys.stdout.flush()

print()
print("Each maximum is over the indicated finite quaternion box.")
print("The calculation compares exact rational ratios of consecutive sorted entry squares.")
