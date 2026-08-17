#!/usr/bin/env python3
"""Exact verification of the *distinct-product condition* for the seed tuples
found by `order3k_search.py`, for k = 2 … 7.

What this does and does not establish
-------------------------------------
For any k seeds `A_1 … A_k` of size 3x3 with `A_i A_i^T = g_i I`, the reindexed
Kronecker product (kron9 / kron27 blocks combined lexicographically) is an Euler
magic matrix of order 3^k with constant `g_1 … g_k`.  That half is a *theorem*,
proved in Lean: `EulerSpectrum.exists_eulerMagic_three_pow_prod`.

Its entry squares are exactly the 9^k products of one entry square from each
seed (`EulerSpectrum.isProper_kronLex_of_injective`,
`isProper_kron9_of_injective`, `isProper_kron27_of_injective`), so the product
matrix is PROPER if and only if those 9^k products are pairwise distinct.

This script checks that finite condition exactly, in Python, for the tuples
found by the search.  For k = 2,3,4,5 the resulting witnesses are additionally
verified inside the Lean kernel (orders 9, 27, 81, 243).  For k = 6,7 only this
exact computation exists, so the corresponding statements are
PYTHON/EXACT-COMPUTATION VERIFIED, not LEAN KERNEL VERIFIED.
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
