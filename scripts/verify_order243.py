#!/usr/bin/env python3
"""Independent exact verification of the order-243 witness, written from
Definition 1.1 (seed/definition.md) directly, with fault-injection controls.

    M243 = kronLex (kron27 A B C) (kron9 D E)          (243 = 27 * 9 = 3^5)

The reindexings are exactly the ones used in Lean (`Order27.rowIdx/colIdx`,
`Order9.rowIdx/colIdx`, `finProdFinEquiv` for the lexicographic product), so this
also cross-checks that the Lean object and the object checked here agree.

Exit code 0 iff every check passes and every fault-injection control fires.
"""
import sys
from math import gcd, isqrt
from functools import reduce

# Order9.rowIdx / Order9.colIdx of work/lean/EulerOrder9General.lean
ROW9 = [(0, 0), (1, 1), (2, 2), (1, 2), (2, 0), (0, 1), (2, 1), (0, 2), (1, 0)]
COL9 = [(i // 3, i % 3) for i in range(9)]

# Order27.rowIdx / Order27.colIdx of work/lean/EulerOrder27General.lean
ROW27 = [(0,0,0),(1,0,0),(2,0,0),(0,1,2),(1,1,2),(2,1,2),(0,2,1),(1,2,1),(2,2,1),
         (0,1,1),(1,1,1),(2,1,1),(0,2,0),(1,2,0),(2,2,0),(0,0,2),(1,0,2),(2,0,2),
         (0,2,2),(1,2,2),(2,2,2),(0,0,1),(1,0,1),(2,0,1),(0,1,0),(1,1,0),(2,1,0)]
COL27 = [(x // 9, (x // 3) % 3, x % 3) for x in range(27)]

# the five seeds, from work/scripts/order3k_search.py (quaternion box |.| <= 16)
A = [[28, 47, 16], [44, -32, 17], [23, 4, -52]]
B = [[75, 54, 22], [50, -78, 21], [30, -5, -90]]
C = [[79, 122, 22], [118, -82, 31], [38, 1, -142]]
D = [[163, 146, 74], [134, -179, 58], [94, 2, -211]]
E = [[-53, 382, 226], [346, -107, 262], [278, 206, -283]]

failures = []


def check(name, cond):
    print(("  [PASS] " if cond else "  [FAIL] ") + name)
    if not cond:
        failures.append(name)
    return cond


def kron9(P, Q):
    return [[P[ROW9[i][0]][COL9[j][0]] * Q[ROW9[i][1]][COL9[j][1]]
             for j in range(9)] for i in range(9)]


def kron27(P, Q, R):
    return [[P[ROW27[i][0]][COL27[j][0]] * Q[ROW27[i][1]][COL27[j][1]]
             * R[ROW27[i][2]][COL27[j][2]] for j in range(27)] for i in range(27)]


def kron_lex(P, Q):
    a, b = len(P), len(Q)
    return [[P[x // b][y // b] * Q[x % b][y % b] for y in range(a * b)]
            for x in range(a * b)]


def is_euler_magic_proper(M, gamma):
    n = len(M)
    shape = all(len(r) == n for r in M)
    prod_ok = all(sum(M[i][k] * M[j][k] for k in range(n)) == (gamma if i == j else 0)
                  for i in range(n) for j in range(n))
    prodT_ok = all(sum(M[k][i] * M[k][j] for k in range(n)) == (gamma if i == j else 0)
                   for i in range(n) for j in range(n))
    diag = sum(M[i][i] ** 2 for i in range(n)) == gamma
    anti = sum(M[i][n - 1 - i] ** 2 for i in range(n)) == gamma
    proper = len({M[i][j] ** 2 for i in range(n) for j in range(n)}) == n * n
    return {"shape": shape, "MMt": prod_ok, "MtM": prodT_ok, "diagonal": diag,
            "antidiagonal": anti, "proper": proper}


gA = sum(x * x for x in A[0])
gB = sum(x * x for x in B[0])
gC = sum(x * x for x in C[0])
gD = sum(x * x for x in D[0])
gE = sum(x * x for x in E[0])
GAMMA = gA * gB * gC * gD * gE
M243 = kron_lex(kron27(A, B, C), kron9(D, E))

print("Order-243 witness, gamma =", GAMMA,
      "= %d * %d * %d * %d * %d" % (gA, gB, gC, gD, gE))
res = is_euler_magic_proper(M243, GAMMA)
for k, v in res.items():
    check(f"Definition 1.1 / {k}", v)
check("gamma != 0", GAMMA != 0)
check("gamma is a perfect square (forced for odd order)", isqrt(GAMMA) ** 2 == GAMMA)
print("  gamma =", GAMMA, "=", isqrt(GAMMA), "^2")
g0 = reduce(gcd, [abs(x) for r in M243 for x in r])
print("  entry gcd =", g0)
check("entry gcd = 1 (primitive)", g0 == 1)
check("number of distinct entry squares = 59049",
      len({x * x for r in M243 for x in r}) == 59049)

print("\nFactor checks:")
for nm, F, g in (("A", A, gA), ("B", B, gB), ("C", C, gC), ("D", D, gD), ("E", E, gE)):
    check(f"{nm} is orthogonal-type with 9 distinct entry squares",
          all(sum(F[i][k] * F[j][k] for k in range(3)) == (g if i == j else 0)
              for i in range(3) for j in range(3))
          and len({x * x for r in F for x in r}) == 9)
    check(f"{nm} is NOT Euler magic (a diagonal condition fails)",
          sum(F[i][i] ** 2 for i in range(3)) != g
          or sum(F[i][2 - i] ** 2 for i in range(3)) != g)

print("\nProperness is exactly the distinct-product condition on the five seeds:")
sets = [[x * x for r in F for x in r] for F in (A, B, C, D, E)]
prods = {1}
for s in sets:
    prods = {p * v for p in prods for v in s}
check("the 9^5 = 59049 products of entry squares are pairwise distinct",
      len(prods) == 59049)
check("those products are exactly the entry squares of M243",
      prods == {x * x for r in M243 for x in r})

print("\nIntermediate blocks are Euler magic:")
P27 = kron27(A, B, C)
Q9 = kron9(D, E)
r = is_euler_magic_proper(P27, gA * gB * gC)
check("kron27 A B C satisfies conditions (1),(2),(3)",
      r["MMt"] and r["MtM"] and r["diagonal"] and r["antidiagonal"])
r = is_euler_magic_proper(Q9, gD * gE)
check("kron9 D E satisfies conditions (1),(2),(3)",
      r["MMt"] and r["MtM"] and r["diagonal"] and r["antidiagonal"])

print("\nFault-injection controls (each must FAIL a condition):")


def control(name, M, gamma):
    r = is_euler_magic_proper(M, gamma)
    fired = not all(r.values())
    print(("  [PASS] " if fired else "  [FAIL] ") + name +
          ("  (broken: " + ",".join(k for k, v in r.items() if not v) + ")" if fired else ""))
    if not fired:
        failures.append("control " + name)


bad = [row[:] for row in M243]
bad[0][0] += 1
control("single entry perturbed", bad, GAMMA)

bad = [row[:] for row in M243]
bad[0], bad[1] = bad[1], bad[0]
control("two rows swapped", bad, GAMMA)

control("wrong gamma", M243, GAMMA + 1)

bad = [row[:] for row in M243]
bad[5][7] = bad[5][8]
control("duplicate entry magnitude introduced", bad, GAMMA)

bad = [[2 * x for x in r] for r in M243]
control("matrix scaled by 2, gamma unchanged", bad, GAMMA)

plain = kron_lex(kron_lex(kron_lex(A, B), C), kron_lex(D, E))
control("plain (unreindexed) Kronecker product of the five seeds", plain, GAMMA)

scaled = [[2 * x for x in r] for r in M243]
r = is_euler_magic_proper(scaled, 4 * GAMMA)
check("positive control: 2*M is Euler magic and proper with 4*gamma", all(r.values()))

print()
print("FAILURES:", len(failures))
if failures:
    for f in failures:
        print(" -", f)
    sys.exit(1)
print("RESULT: ORDER-243 WITNESS VERIFIED (Definition 1.1, proper)")
