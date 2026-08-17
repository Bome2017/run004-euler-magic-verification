#!/usr/bin/env python3
"""Independent exact verification of the order-81 witness, written from
Definition 1.1 (seed/definition.md) directly, with fault-injection controls.

The matrix is rebuilt from its four 3x3 seeds using exactly the two reindexings
used in Lean (`Order9.kron9` for each pair, then the lexicographic Kronecker
product `kronLex`), so this also cross-checks that the Lean object and the
object checked here are the same matrix.

Exit code 0 iff every check passes and every fault-injection control fires.
"""
import sys
from math import gcd, isqrt
from functools import reduce

# Order9.rowIdx / Order9.colIdx of work/lean/EulerOrder9General.lean
ROW9 = [(0, 0), (1, 1), (2, 2), (1, 2), (2, 0), (0, 1), (2, 1), (0, 2), (1, 0)]
COL9 = [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]

A = [[92, 44, 25], [40, -95, 20], [31, -8, -100]]
B = [[66, 102, 49], [94, -81, 42], [63, 14, -114]]
C = [[-2, 127, 74], [113, -46, 82], [94, 58, -97]]
D = [[26, 134, 103], [118, -89, 86], [121, 58, -106]]

failures = []


def check(name, cond):
    print(("  [PASS] " if cond else "  [FAIL] ") + name)
    if not cond:
        failures.append(name)
    return cond


def kron9(P, Q):
    return [[P[ROW9[i][0]][COL9[j][0]] * Q[ROW9[i][1]][COL9[j][1]]
             for j in range(9)] for i in range(9)]


def kron_lex(P, Q):
    a, b = len(P), len(Q)
    return [[P[x // b][y // b] * Q[x % b][y % b] for y in range(a*b)]
            for x in range(a*b)]


def is_euler_magic_proper(M, gamma):
    n = len(M)
    prod_ok = all(sum(M[i][k]*M[j][k] for k in range(n)) == (gamma if i == j else 0)
                  for i in range(n) for j in range(n))
    prodT_ok = all(sum(M[k][i]*M[k][j] for k in range(n)) == (gamma if i == j else 0)
                   for i in range(n) for j in range(n))
    diag = sum(M[i][i]**2 for i in range(n)) == gamma
    anti = sum(M[i][n-1-i]**2 for i in range(n)) == gamma
    proper = len({M[i][j]**2 for i in range(n) for j in range(n)}) == n*n
    return {"MMt": prod_ok, "MtM": prodT_ok, "diagonal": diag,
            "antidiagonal": anti, "proper": proper}


gA = sum(x*x for x in A[0])
gB = sum(x*x for x in B[0])
gC = sum(x*x for x in C[0])
gD = sum(x*x for x in D[0])
GAMMA = gA * gB * gC * gD
M81 = kron_lex(kron9(A, B), kron9(C, D))

print("Order-81 witness, gamma =", GAMMA, "= %d * %d * %d * %d" % (gA, gB, gC, gD))
res = is_euler_magic_proper(M81, GAMMA)
for k, v in res.items():
    check(f"Definition 1.1 / {k}", v)
check("gamma != 0", GAMMA != 0)
check("gamma is a perfect square (forced for odd order)", isqrt(GAMMA)**2 == GAMMA)
print("  gamma =", GAMMA, "=", isqrt(GAMMA), "^2")
check("gamma matches the constant asserted in Lean", GAMMA == 119549586891519225)
g0 = reduce(gcd, [abs(x) for r in M81 for x in r])
print("  entry gcd =", g0)
check("entry gcd = 1 (primitive)", g0 == 1)
check("number of distinct entry squares = 6561",
      len({x*x for r in M81 for x in r}) == 6561)

print("\nFactor checks:")
for nm, F, g in (("A", A, gA), ("B", B, gB), ("C", C, gC), ("D", D, gD)):
    check(f"{nm} is orthogonal-type with 9 distinct entry squares",
          all(sum(F[i][k]*F[j][k] for k in range(3)) == (g if i == j else 0)
              for i in range(3) for j in range(3))
          and len({x*x for r in F for x in r}) == 9)
    check(f"{nm} is NOT Euler magic (a diagonal condition fails)",
          sum(F[i][i]**2 for i in range(3)) != g
          or sum(F[i][2-i]**2 for i in range(3)) != g)

print("\nIntermediate order-9 blocks are Euler magic (but not proper is not claimed):")
for nm, P, g in (("kron9 A B", kron9(A, B), gA*gB), ("kron9 C D", kron9(C, D), gC*gD)):
    r = is_euler_magic_proper(P, g)
    check(f"{nm} satisfies conditions (1),(2),(3) with gamma = {g}",
          r["MMt"] and r["MtM"] and r["diagonal"] and r["antidiagonal"])

print("\nFault-injection controls (each must FAIL a condition):")


def control(name, M, gamma):
    r = is_euler_magic_proper(M, gamma)
    fired = not all(r.values())
    print(("  [PASS] " if fired else "  [FAIL] ") + name +
          ("  (broken: " + ",".join(k for k, v in r.items() if not v) + ")" if fired else ""))
    if not fired:
        failures.append("control " + name)


bad = [row[:] for row in M81]
bad[0][0] += 1
control("single entry perturbed", bad, GAMMA)

bad = [row[:] for row in M81]
bad[0], bad[1] = bad[1], bad[0]
control("two rows swapped", bad, GAMMA)

control("wrong gamma", M81, GAMMA + 1)

bad = [row[:] for row in M81]
bad[5][7] = bad[5][8]
control("duplicate entry magnitude introduced", bad, GAMMA)

bad = [[2*x for x in r] for r in M81]
control("matrix scaled by 2, gamma unchanged", bad, GAMMA)

# the *unpermuted* Kronecker product of the four seeds must fail the diagonal
# conditions: the reindexing is what makes them hold
plain = kron_lex(kron_lex(A, B), kron_lex(C, D))
control("plain (unreindexed) Kronecker product of the four seeds", plain, GAMMA)

scaled = [[2*x for x in r] for r in M81]
r = is_euler_magic_proper(scaled, 4*GAMMA)
check("positive control: 2*M is Euler magic and proper with 4*gamma", all(r.values()))

print()
print("FAILURES:", len(failures))
if failures:
    for f in failures:
        print(" -", f)
    sys.exit(1)
print("RESULT: ORDER-81 WITNESS VERIFIED (Definition 1.1, proper)")
sys.exit(0)
