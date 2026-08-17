#!/usr/bin/env python3
"""Independent exact verification of the order-9 witness, written from
Definition 1.1 (seed/definition.md) directly, with fault-injection controls.

Definition 1.1.  M in Z^{n x n} is Euler magic with constant gamma != 0 if
  (1) M M^t = gamma I_n
  (2) sum_i m_{i,i}^2      = gamma
  (3) sum_i m_{i,n+1-i}^2  = gamma
and M is proper if the n^2 values m_{i,j}^2 are pairwise distinct.

Exit code 0 iff every check passes and every fault-injection control fires.
"""
import json
import sys
from math import gcd
from functools import reduce

M9 = [
    [2100, 1512, 616, 3525, 2538, 1034, 1200, 864, 352],
    [2200, -3432, 924, -1600, 2496, -672, 850, -1326, 357],
    [690, -115, -2070, 120, -20, -360, -1560, 260, 4680],
    [1320, -220, -3960, -960, 160, 2880, 510, -85, -1530],
    [1725, 1242, 506, 300, 216, 88, -3900, -2808, -1144],
    [1400, -2184, 588, 2350, -3666, 987, 800, -1248, 336],
    [1150, -1794, 483, 200, -312, 84, -2600, 4056, -1092],
    [840, -140, -2520, 1410, -235, -4230, 480, -80, -1440],
    [3300, 2376, 968, -2400, -1728, -704, 1275, 918, 374],
]
GAMMA = 29322225

failures = []


def check(name, cond):
    print(("  [PASS] " if cond else "  [FAIL] ") + name)
    if not cond:
        failures.append(name)
    return cond


def is_euler_magic_proper(M, gamma, verbose=True):
    """Returns dict of the four Definition 1.1 conditions."""
    n = len(M)
    rows_ok = all(len(r) == n for r in M)
    prod_ok = all(
        sum(M[i][k] * M[j][k] for k in range(n)) == (gamma if i == j else 0)
        for i in range(n) for j in range(n))
    # columns checked separately rather than inferred
    prodT_ok = all(
        sum(M[k][i] * M[k][j] for k in range(n)) == (gamma if i == j else 0)
        for i in range(n) for j in range(n))
    diag_ok = sum(M[i][i] ** 2 for i in range(n)) == gamma
    anti_ok = sum(M[i][n - 1 - i] ** 2 for i in range(n)) == gamma
    sqs = [M[i][j] ** 2 for i in range(n) for j in range(n)]
    proper_ok = len(set(sqs)) == n * n
    return {"shape": rows_ok, "MMt": prod_ok, "MtM": prodT_ok,
            "diagonal": diag_ok, "antidiagonal": anti_ok, "proper": proper_ok}


print("Order-9 witness, gamma =", GAMMA)
res = is_euler_magic_proper(M9, GAMMA)
for k, v in res.items():
    check(f"Definition 1.1 / {k}", v)

check("gamma != 0", GAMMA != 0)
check("gamma is a perfect square (forced for odd order)",
      int(round(GAMMA ** 0.5)) ** 2 == GAMMA)
print("  gamma =", GAMMA, "=", int(round(GAMMA ** 0.5)), "^2")
g0 = reduce(gcd, [abs(x) for r in M9 for x in r])
print("  entry gcd =", g0)
check("entry gcd = 1 (primitive)", g0 == 1)
check("number of distinct entry squares = 81",
      len({x * x for r in M9 for x in r}) == 81)

# ---- fault injection controls: each perturbation must break something ----
print("\nFault-injection controls (each must FAIL a condition):")


def control(name, M, gamma):
    r = is_euler_magic_proper(M, gamma)
    fired = not all(r.values())
    print(("  [PASS] " if fired else "  [FAIL] ") + name +
          ("  (broken: " + ",".join(k for k, v in r.items() if not v) + ")" if fired else ""))
    if not fired:
        failures.append("control " + name)


bad = [row[:] for row in M9]
bad[0][0] += 1
control("single entry perturbed", bad, GAMMA)

bad = [row[:] for row in M9]
bad[0], bad[1] = bad[1], bad[0]
control("two rows swapped (diagonal conditions must break)", bad, GAMMA)

bad = [row[:] for row in M9]
for i in range(9):
    for j in range(9):
        bad[i][j] *= 2
control("matrix scaled by 2, gamma unchanged", bad, GAMMA)

control("wrong gamma", M9, GAMMA + 1)

bad = [row[:] for row in M9]
bad[3][2] = bad[3][3]
control("duplicate entry magnitude introduced", bad, GAMMA)

# scaling by 2 with gamma scaled by 4 must still be Euler magic but is a
# non-primitive example; check that the checker accepts it
scaled = [[2 * x for x in r] for r in M9]
r = is_euler_magic_proper(scaled, 4 * GAMMA)
check("positive control: 2*M is Euler magic and proper with 4*gamma", all(r.values()))

# ---- cross-check the Kronecker provenance ----
print("\nProvenance cross-check (Kronecker factorisation):")
A = [[28, 47, 16], [44, -32, 17], [23, 4, -52]]
B = [[75, 54, 22], [50, -78, 21], [30, -5, -90]]
perm = [0, 4, 8, 5, 6, 1, 7, 2, 3]
K = [[A[i][k] * B[j][l] for k in range(3) for l in range(3)]
     for i in range(3) for j in range(3)]
built = [K[perm[i]] for i in range(9)]
check("M9 equals the row-permuted Kronecker product A (x) B", built == M9)
gA = sum(x * x for x in A[0])
gB = sum(x * x for x in B[0])
check("gamma = gamma_A * gamma_B", gA * gB == GAMMA)
check("A is orthogonal-type with 9 distinct squares",
      all(sum(A[i][k] * A[j][k] for k in range(3)) == (gA if i == j else 0)
          for i in range(3) for j in range(3))
      and len({x * x for r in A for x in r}) == 9)
check("B is orthogonal-type with 9 distinct squares",
      all(sum(B[i][k] * B[j][k] for k in range(3)) == (gB if i == j else 0)
          for i in range(3) for j in range(3))
      and len({x * x for r in B for x in r}) == 9)
check("neither factor satisfies the diagonal conditions (so neither is Euler magic)",
      sum(A[i][i] ** 2 for i in range(3)) != gA
      and sum(B[i][i] ** 2 for i in range(3)) != gB)

print()
print("FAILURES:", len(failures))
if failures:
    for f in failures:
        print(" -", f)
    sys.exit(1)
print("RESULT: ORDER-9 WITNESS VERIFIED (Definition 1.1, proper)")
sys.exit(0)
