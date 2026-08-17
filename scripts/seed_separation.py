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
sys.path.insert(0, 'work/scripts')
from order81_build import seeds

print("box  usable seeds  max over seeds of (min pairwise ratio of entry squares)")
for box in (8, 12, 16, 20, 24, 28):
    sd = seeds(box)
    best = (0.0, None)
    n = 0
    for g, M in sd:
        sq = sorted(v * v for r in M for v in r)
        if len(set(sq)) < 9 or sq[0] == 0:
            continue
        n += 1
        mr = min(sq[i + 1] / sq[i] for i in range(8))
        if mr > best[0]:
            best = (mr, (g, M))
    print("%3d  %12d  %.4f   %s" % (box, n, best[0], best[1]))
    sys.stdout.flush()

print()
print("Reading: the nine entry squares of a 3x3 orthogonality-type integer matrix")
print("always contain two within a factor of about 1.3, and the achievable value")
print("grows extremely slowly with the size of the search box.  Structurally, the")
print("quaternion parametrisation puts the six off-diagonal entries into three")
print("pairs 2(xy -+ wz), 2(xz -+ wy), 2(yz -+ wx); a pair is widely separated only")
print("when it nearly cancels, and the three cancellation conditions z ~ xy,")
print("y ~ xz, x ~ yz force w,x,y,z to be comparable, which forbids separation in")
print("all three pairs at once.  So the scale-separation route to an infinite")
print("3^k family is blocked, although the distinct-product condition itself is")
print("satisfiable (verified for k <= 7).")
