#!/usr/bin/env python3
"""Exact verification of the *distinct-product condition* for the seed tuples
found by `order3k_search.py`, for k = 2 … 7.

These finite checks verify each supplied tuple in exact integer arithmetic.
The squared entries of the reindexed tensor matrix are products of one
squared entry from each seed. Pairwise distinct products give properness.

For orders 9, 27, 81 and 243, the original Lean artifact proves existence
using the witnesses identified in the paper's Table 1. In particular the
tuples below for orders 27 and 81 have different Gram constants from those
in Table 1. For 729 and 2187 the original artifact provides arithmetic
checks. The separate Google DeepMind project cited in the paper subsequently
formalized existence in both orders.
"""
import sys

# tuples reported by work/scripts/order3k_search.py
TUPLES = {
    2: [[[28, 47, 16], [44, -32, 17], [23, 4, -52]],
        [[50, 78, 21], [75, -54, 22], [30, 5, -90]]],
    3: [[[28, 47, 16], [44, -32, 17], [23, 4, -52]],
        [[50, 78, 21], [75, -54, 22], [30, 5, -90]],
        [[79, 122, 22], [118, -82, 31], [38, 1, -142]]],
    4: [[[28, 47, 16], [44, -32, 17], [23, 4, -52]],
        [[50, 78, 21], [75, -54, 22], [30, 5, -90]],
        [[79, 122, 22], [118, -82, 31], [38, 1, -142]],
        [[163, 146, 74], [134, -179, 58], [94, 2, -211]]],
    5: [[[28, 47, 16], [44, -32, 17], [23, 4, -52]],
        [[75, 54, 22], [50, -78, 21], [30, -5, -90]],
        [[79, 122, 22], [118, -82, 31], [38, 1, -142]],
        [[163, 146, 74], [134, -179, 58], [94, 2, -211]],
        [[-53, 382, 226], [346, -107, 262], [278, 206, -283]]],
    6: [[[28, 47, 16], [44, -32, 17], [23, 4, -52]],
        [[50, 78, 21], [75, -54, 22], [30, 5, -90]],
        [[79, 122, 22], [118, -82, 31], [38, 1, -142]],
        [[163, 146, 74], [134, -179, 58], [94, 2, -211]],
        [[251, 262, 166], [242, -299, 106], [194, 34, -347]],
        [[103, 446, 218], [302, -233, 334], [394, 62, -313]]],
    7: [[[28, 47, 16], [44, -32, 17], [23, 4, -52]],
        [[50, 78, 21], [75, -54, 22], [30, 5, -90]],
        [[79, 122, 22], [118, -82, 31], [38, 1, -142]],
        [[163, 146, 74], [134, -179, 58], [94, 2, -211]],
        [[251, 262, 166], [242, -299, 106], [194, 34, -347]],
        [[-89, 662, 206], [298, -151, 614], [626, 166, -263]],
        [[-127, 622, 346], [466, -193, 518], [538, 314, -367]]],
}

failures = []


def check(name, cond):
    print(("  [PASS] " if cond else "  [FAIL] ") + name)
    if not cond:
        failures.append(name)
    return cond


def orth_constant(A):
    g = sum(x * x for x in A[0])
    ok = all(sum(A[i][t] * A[j][t] for t in range(3)) == (g if i == j else 0)
             for i in range(3) for j in range(3))
    return g if ok else None


for k in sorted(TUPLES):
    print(f"\nk = {k}   (order 3^{k} = {3 ** k},  {9 ** k} products)")
    seeds = TUPLES[k]
    gammas = []
    good = True
    for idx, A in enumerate(seeds):
        g = orth_constant(A)
        sq = [x * x for r in A for x in r]
        ok = (g is not None) and len(set(sq)) == 9 and 0 not in sq
        good &= check(f"seed {idx}: A A^T = {g} I, 9 distinct nonzero entry squares", ok)
        gammas.append(g)
    gam = 1
    for g in gammas:
        gam *= g
    print("  gamma =", gam)
    prods = {1}
    for A in seeds:
        sq = [x * x for r in A for x in r]
        prods = {p * v for p in prods for v in sq}
    check(f"the {9 ** k} products of entry squares are pairwise distinct",
          len(prods) == 9 ** k)
    sys.stdout.flush()

print()
print("FAILURES:", len(failures))
if failures:
    for f in failures:
        print(" -", f)
    sys.exit(1)
print("RESULT: distinct-product condition verified exactly for k = 2..7")
print("        (orders 9, 27, 81, 243, 729, 2187 in the 3^k family)")
