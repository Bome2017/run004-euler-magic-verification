#!/usr/bin/env python3
"""Independent exact verification of the order-27 witness, written from
Definition 1.1 (seed/definition.md) directly, with fault-injection controls.

Definition 1.1.  M in Z^{n x n} is Euler magic with constant gamma != 0 if
  (1) M M^t = gamma I_n
  (2) sum_i m_{i,i}^2      = gamma
  (3) sum_i m_{i,n+1-i}^2  = gamma
and M is proper if the n^2 values m_{i,j}^2 are pairwise distinct.

The witness is rebuilt here from its three 3x3 factors and the reindexing used
in `work/lean/EulerOrder27General.lean`, so this script also cross-checks that
the Lean object and the Python object are the same matrix.

Exit code 0 iff every check passes and every fault-injection control fires.
"""
import sys
from math import gcd, isqrt
from functools import reduce

A = [[51, 46, 18], [42, -54, 19], [26, -3, -66]]
B = [[31, 86, 38], [74, -47, 46], [58, 14, -79]]
C = [[-1, 100, 32], [80, -20, 65], [68, 25, -76]]

# rowIdx of work/lean/EulerOrder27General.lean, transcribed by hand from the
# Lean source (NOT recomputed from the linear map, so that a mismatch between
# the Lean file and the intended reindexing would show up here).
ROWIDX = [(0,0,0),(1,0,0),(2,0,0),(0,1,2),(1,1,2),(2,1,2),(0,2,1),(1,2,1),(2,2,1),
          (0,1,1),(1,1,1),(2,1,1),(0,2,0),(1,2,0),(2,2,0),(0,0,2),(1,0,2),(2,0,2),
          (0,2,2),(1,2,2),(2,2,2),(0,0,1),(1,0,1),(2,0,1),(0,1,0),(1,1,0),(2,1,0)]
COLIDX = [(x // 9, (x // 3) % 3, x % 3) for x in range(27)]

failures = []


def check(name, cond):
    print(("  [PASS] " if cond else "  [FAIL] ") + name)
    if not cond:
        failures.append(name)
    return cond


def build():
    return [[A[ROWIDX[i][0]][COLIDX[j][0]] * B[ROWIDX[i][1]][COLIDX[j][1]]
             * C[ROWIDX[i][2]][COLIDX[j][2]] for j in range(27)] for i in range(27)]


def is_euler_magic_proper(M, gamma):
    n = len(M)
    rows_ok = all(len(r) == n for r in M)
    prod_ok = all(
        sum(M[i][k] * M[j][k] for k in range(n)) == (gamma if i == j else 0)
        for i in range(n) for j in range(n))
    prodT_ok = all(
        sum(M[k][i] * M[k][j] for k in range(n)) == (gamma if i == j else 0)
        for i in range(n) for j in range(n))
    diag_ok = sum(M[i][i] ** 2 for i in range(n)) == gamma
    anti_ok = sum(M[i][n - 1 - i] ** 2 for i in range(n)) == gamma
    sqs = [M[i][j] ** 2 for i in range(n) for j in range(n)]
    proper_ok = len(set(sqs)) == n * n
    return {"shape": rows_ok, "MMt": prod_ok, "MtM": prodT_ok,
            "diagonal": diag_ok, "antidiagonal": anti_ok, "proper": proper_ok}


gA = sum(x * x for x in A[0])
gB = sum(x * x for x in B[0])
gC = sum(x * x for x in C[0])
GAMMA = gA * gB * gC
M27 = build()

print("Order-27 witness, gamma =", GAMMA, "= %d * %d * %d" % (gA, gB, gC))
res = is_euler_magic_proper(M27, GAMMA)
for k, v in res.items():
    check(f"Definition 1.1 / {k}", v)

check("gamma != 0", GAMMA != 0)
check("gamma is a perfect square (forced for odd order)", isqrt(GAMMA) ** 2 == GAMMA)
print("  gamma =", GAMMA, "=", isqrt(GAMMA), "^2")
check("gamma matches the constant asserted in Lean", GAMMA == 544710422025)
g0 = reduce(gcd, [abs(x) for r in M27 for x in r])
print("  entry gcd =", g0)
check("entry gcd = 1 (primitive)", g0 == 1)
check("number of distinct entry squares = 729",
      len({x * x for r in M27 for x in r}) == 729)

print("\nFactor checks:")
for nm, F, g in (("A", A, gA), ("B", B, gB), ("C", C, gC)):
    check(f"{nm} is orthogonal-type with 9 distinct entry squares",
          all(sum(F[i][k] * F[j][k] for k in range(3)) == (g if i == j else 0)
              for i in range(3) for j in range(3))
          and len({x * x for r in F for x in r}) == 9)
    check(f"{nm} is NOT Euler magic (a diagonal condition fails)",
          sum(F[i][i] ** 2 for i in range(3)) != g
          or sum(F[i][2 - i] ** 2 for i in range(3)) != g)

print("\nReindexing checks:")
check("rowIdx is a bijection onto (Z/3)^3", len(set(ROWIDX)) == 27)
MROW = [(0, 0, 1), (1, 1, 0), (1, 2, 0)]
recomputed = []
for x in range(27):
    d = COLIDX[x]
    recomputed.append(tuple(sum(MROW[i][j] * d[j] for j in range(3)) % 3 for i in range(3)))
check("rowIdx equals the linear map r |-> (r2, r0+r1, r0+2r1) over F_3",
      recomputed == ROWIDX)

print("\nFault-injection controls (each must FAIL a condition):")


def control(name, M, gamma):
    r = is_euler_magic_proper(M, gamma)
    fired = not all(r.values())
    print(("  [PASS] " if fired else "  [FAIL] ") + name +
          ("  (broken: " + ",".join(k for k, v in r.items() if not v) + ")" if fired else ""))
    if not fired:
        failures.append("control " + name)


bad = [row[:] for row in M27]
bad[0][0] += 1
control("single entry perturbed", bad, GAMMA)

bad = [row[:] for row in M27]
bad[0], bad[1] = bad[1], bad[0]
control("two rows swapped (diagonal conditions must break)", bad, GAMMA)

bad = [[2 * x for x in r] for r in M27]
control("matrix scaled by 2, gamma unchanged", bad, GAMMA)

control("wrong gamma", M27, GAMMA + 1)

bad = [row[:] for row in M27]
bad[3][2] = bad[3][3]
control("duplicate entry magnitude introduced", bad, GAMMA)

# a reindexing that is NOT one of the good ones must break a diagonal condition
bad = [row[:] for row in M27]
bad = [bad[(i + 1) % 27] for i in range(27)]
control("rows cyclically shifted", bad, GAMMA)

scaled = [[2 * x for x in r] for r in M27]
r = is_euler_magic_proper(scaled, 4 * GAMMA)
check("positive control: 2*M is Euler magic and proper with 4*gamma", all(r.values()))

print()
print("FAILURES:", len(failures))
if failures:
    for f in failures:
        print(" -", f)
    sys.exit(1)
print("RESULT: ORDER-27 WITNESS VERIFIED (Definition 1.1, proper)")
sys.exit(0)
