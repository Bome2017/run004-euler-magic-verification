#!/usr/bin/env python3
"""
Independent exact checks of the witnesses and reindexing criteria in

    Tensor constructions for Euler magic matrices and proper examples of
    orders 9, 27, 81 and 243

This script is written from Definition 1.1 as transcribed in the paper.  It
shares no code with the search that produced the witnesses and no code with the
Lean development. The separate script scripts/seed_separation.py reproduces
the paper's bounded quaternion-ratio calculation.

It also runs fault-injection controls, which MUST fail, to show the checks have
teeth.  A run is good only if it ends with "ALL CHECKS PASSED" and every
control reports FIRED.

Usage:  python3 verify_paper_claims.py [--fast]
        --fast skips the order-2187 distinct-product check (4,782,969 products).
"""
import itertools
import math
import sys

FAST = "--fast" in sys.argv
fails = []
controls = []


def check(name, cond):
    print(("  [PASS] " if cond else "  [FAIL] ") + name)
    if not cond:
        fails.append(name)
    return cond


def control(name, cond_should_be_false):
    """A fault-injection control: cond must be False for the control to fire."""
    fired = not cond_should_be_false
    print(("  [FIRED] " if fired else "  [DID NOT FIRE] ") + name)
    if not fired:
        controls.append(name)


# --------------------------------------------------------------------------
# Definition 1.1, transcribed directly.
# --------------------------------------------------------------------------

def is_orthogonality_factor(A):
    """A A^T = gamma I with gamma != 0; returns gamma or None."""
    n = len(A)
    g = sum(A[0][k] ** 2 for k in range(n))
    if g == 0:
        return None
    for i in range(n):
        for j in range(n):
            s = sum(A[i][k] * A[j][k] for k in range(n))
            if s != (g if i == j else 0):
                return None
    return g


def is_euler_magic(M, gamma):
    """Test Definition 1.1 with its required nonzero Gram scalar."""
    if gamma == 0:
        return False
    n = len(M)
    for i in range(n):
        for j in range(n):
            s = sum(M[i][k] * M[j][k] for k in range(n))
            if s != (gamma if i == j else 0):
                return False
    if sum(M[i][i] ** 2 for i in range(n)) != gamma:
        return False
    if sum(M[i][n - 1 - i] ** 2 for i in range(n)) != gamma:
        return False
    return True


def is_proper(M):
    n = len(M)
    sq = [M[i][j] ** 2 for i in range(n) for j in range(n)]
    return len(set(sq)) == n * n


# --------------------------------------------------------------------------
# Definition 3.2: the L-reindexed tensor product.
# --------------------------------------------------------------------------

def digits(i, k):
    d = []
    for _ in range(k):
        d.append(i % 3)
        i //= 3
    return tuple(reversed(d))          # most significant first


def reindexed_product(L, factors):
    k = len(factors)
    n = 3 ** k
    M = [[0] * n for _ in range(n)]
    for i in range(n):
        v = digits(i, k)
        Lv = tuple(sum(L[r][c] * v[c] for c in range(k)) % 3 for r in range(k))
        for j in range(n):
            w = digits(j, k)
            p = 1
            for t in range(k):
                p *= factors[t][Lv[t]][w[t]]
            M[i][j] = p
    return M


def kron_lex(M, N):
    m, n = len(M), len(N)
    return [[M[i // n][j // n] * N[i % n][j % n] for j in range(m * n)]
            for i in range(m * n)]


L9 = [[1, 1], [2, 1]]
L27 = [[0, 0, 1], [1, 1, 0], [1, 2, 0]]


def supp(v):
    return frozenset(i for i, x in enumerate(v) if x % 3)


def satisfies_star(L, k):
    """Condition (star): supp(L^T s) != supp(s) for all s != 0."""
    for s in itertools.product(range(3), repeat=k):
        if not any(s):
            continue
        Lts = tuple(sum(L[r][c] * s[r] for r in range(k)) % 3 for c in range(k))
        if supp(Lts) == supp(s):
            return False
    return True


# --------------------------------------------------------------------------
# The matrices printed in the paper.
# --------------------------------------------------------------------------

A_ex = [[28, 47, 16], [44, -32, 17], [23, 4, -52]]          # Example 2.3
B_ex = [[75, 54, 22], [50, -78, 21], [30, -5, -90]]

M9_paper = [                                                 # Theorem 4.1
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

TABLE1 = {                                                   # Table 1
    9:   dict(seeds=[A_ex, B_ex],
              gammas=[3249, 9025], gamma=29322225, root=5415),
    27:  dict(seeds=[[[51, 46, 18], [42, -54, 19], [26, -3, -66]],
                     [[31, 86, 38], [74, -47, 46], [58, 14, -79]],
                     [[-1, 100, 32], [80, -20, 65], [68, 25, -76]]],
              gammas=[5041, 9801, 11025], gamma=544710422025, root=738045),
    81:  dict(seeds=[[[92, 44, 25], [40, -95, 20], [31, -8, -100]],
                     [[66, 102, 49], [94, -81, 42], [63, 14, -114]],
                     [[-2, 127, 74], [113, -46, 82], [94, 58, -97]],
                     [[26, 134, 103], [118, -89, 86], [121, 58, -106]]],
              gammas=[11025, 17161, 21609, 29241],
              gamma=119549586891519225, root=345759435),
    243: dict(seeds=[[[28, 47, 16], [44, -32, 17], [23, 4, -52]],
                     [[75, 54, 22], [50, -78, 21], [30, -5, -90]],
                     [[79, 122, 22], [118, -82, 31], [38, 1, -142]],
                     [[163, 146, 74], [134, -179, 58], [94, 2, -211]],
                     [[-53, 382, 226], [346, -107, 262], [278, 206, -283]]],
              gammas=[3249, 9025, 21609, 53361, 199809],
              gamma=6755703761825804241225, root=82193088285),
}

# Appendix A: transcribed from the printed appendix, not from the search output.
EXT = {                                                      # Proposition 7.1
    729: dict(seeds=[[[28, 47, 16], [44, -32, 17], [23, 4, -52]],
                     [[50, 78, 21], [75, -54, 22], [30, 5, -90]],
                     [[79, 122, 22], [118, -82, 31], [38, 1, -142]],
                     [[163, 146, 74], [134, -179, 58], [94, 2, -211]],
                     [[251, 262, 166], [242, -299, 106], [194, 34, -347]],
                     [[103, 446, 218], [302, -233, 334], [394, 62, -313]]],
              gammas=[3249, 9025, 21609, 53361, 159201, 257049],
              gamma=1383621370577137212748452225),
    2187: dict(seeds=[[[28, 47, 16], [44, -32, 17], [23, 4, -52]],
                      [[50, 78, 21], [75, -54, 22], [30, 5, -90]],
                      [[79, 122, 22], [118, -82, 31], [38, 1, -142]],
                      [[163, 146, 74], [134, -179, 58], [94, 2, -211]],
                      [[251, 262, 166], [242, -299, 106], [194, 34, -347]],
                      [[-89, 662, 206], [298, -151, 614], [626, 166, -263]],
                      [[-127, 622, 346], [466, -193, 518], [538, 314, -367]]],
               gammas=[3249, 9025, 21609, 53361, 159201, 488601, 522729],
               gamma=1374777097726234503832371133749225),
}


def direct_sum(L, L2):
    k, m = len(L), len(L2)
    Z = [[0] * (k + m) for _ in range(k + m)]
    for i in range(k):
        for j in range(k):
            Z[i][j] = L[i][j]
    for i in range(m):
        for j in range(m):
            Z[k + i][k + j] = L2[i][j]
    return Z


def distinct_products(seeds):
    cells = [[A[i][j] ** 2 for i in range(3) for j in range(3)] for A in seeds]
    seen = set()
    for combo in itertools.product(*cells):
        p = 1
        for c in combo:
            p *= c
        if p in seen:
            return False
        seen.add(p)
    return True


# ==========================================================================
print("\n=== Section 2: orthogonality factors (Example 2.3, Lemma 2.4) ===")
gA = is_orthogonality_factor(A_ex)
gB = is_orthogonality_factor(B_ex)
check("A is an orthogonality factor with gamma = 3249", gA == 3249)
check("B is an orthogonality factor with gamma = 9025", gB == 9025)
check("3249 = 57^2 and 9025 = 95^2", 57 ** 2 == 3249 and 95 ** 2 == 9025)
check("A main-diagonal square-sum = 4512 != 3249",
      sum(A_ex[i][i] ** 2 for i in range(3)) == 4512)
check("B main-diagonal square-sum = 19809 != 9025",
      sum(B_ex[i][i] ** 2 for i in range(3)) == 19809)
check("neither A nor B is Euler magic",
      not is_euler_magic(A_ex, gA) and not is_euler_magic(B_ex, gB))
check("A entry squares = {16,256,289,529,784,1024,1936,2209,2704}",
      sorted(A_ex[i][j] ** 2 for i in range(3) for j in range(3))
      == [16, 256, 289, 529, 784, 1024, 1936, 2209, 2704])
check("B entry squares = {25,441,484,900,2500,2916,5625,6084,8100}",
      sorted(B_ex[i][j] ** 2 for i in range(3) for j in range(3))
      == [25, 441, 484, 900, 2500, 2916, 5625, 6084, 8100])
# Lemma 2.4: entry-square array is semi-magic
for nm, A, g in (("A", A_ex, gA), ("B", B_ex, gB)):
    a = [[A[i][j] ** 2 for j in range(3)] for i in range(3)]
    check(f"{nm}: entry-square array is semi-magic with line sum {g}",
          all(sum(r) == g for r in a)
          and all(sum(a[i][j] for i in range(3)) == g for j in range(3)))

print("\n=== Lemma 2.5: quaternion parametrisation and square constants ===")


def rot(w, x, y, z):
    return [[w * w + x * x - y * y - z * z, 2 * (x * y - w * z), 2 * (x * z + w * y)],
            [2 * (x * y + w * z), w * w - x * x + y * y - z * z, 2 * (y * z - w * x)],
            [2 * (x * z - w * y), 2 * (y * z + w * x), w * w - x * x - y * y + z * z]]


ok = True
for w, x, y, z in itertools.product(range(-4, 5), repeat=4):
    N = w * w + x * x + y * y + z * z
    if N == 0:
        continue
    if is_orthogonality_factor(rot(w, x, y, z)) != N * N:
        ok = False
        break
check("R(w,x,y,z) R^T = N^2 I for all |w|,|x|,|y|,|z| <= 4", ok)


def equiv_mod_symmetries(R, T):
    for M0 in (R, [list(r) for r in zip(*R)]):
        for rp in itertools.permutations(range(3)):
            for cp in itertools.permutations(range(3)):
                P = [[M0[rp[i]][cp[j]] for j in range(3)] for i in range(3)]
                for rs in itertools.product((1, -1), repeat=3):
                    for cs in itertools.product((1, -1), repeat=3):
                        if all(rs[i] * cs[j] * P[i][j] == T[i][j]
                               for i in range(3) for j in range(3)):
                            return True
    return False


check("A ~ R(-6,-4,-2,-1) modulo transpose/row-col perms/row-col signs",
      equiv_mod_symmetries(rot(-6, -4, -2, -1), A_ex))
check("B ~ R(-7,-6,-3,-1) modulo transpose/row-col perms/row-col signs",
      equiv_mod_symmetries(rot(-7, -6, -3, -1), B_ex))
check("every Table 1 factor constant is a perfect square",
      all(math.isqrt(g) ** 2 == g
          for d in TABLE1.values() for g in d["gammas"]))

print("\n=== Section 3: the criterion (Theorem 3.4, Cor 3.9) ===")
check("L_9 satisfies (star)", satisfies_star(L9, 2))
check("L_27 satisfies (star)", satisfies_star(L27, 3))
check("L_9 is invertible over F_3", (1 * 1 - 1 * 2) % 3 != 0)

# Theorem 3.4 on random semi-magic arrays, for both L
import random
rng = random.Random(20260815)


def rand_semimagic(g):
    a = [[0] * 3 for _ in range(3)]
    for p in range(2):
        for q in range(2):
            a[p][q] = rng.randint(-40, 40)
    a[0][2] = g - a[0][0] - a[0][1]
    a[1][2] = g - a[1][0] - a[1][1]
    a[2][0] = g - a[0][0] - a[1][0]
    a[2][1] = g - a[0][1] - a[1][1]
    a[2][2] = a[0][0] + a[0][1] + a[1][0] + a[1][1] - g
    return a


def diag_sums_from_arrays(L, arrs):
    k = len(arrs)
    main = anti = 0
    for i in range(3 ** k):
        v = digits(i, k)
        Lv = tuple(sum(L[r][c] * v[c] for c in range(k)) % 3 for r in range(k))
        m = a = 1
        for t in range(k):
            m *= arrs[t][Lv[t]][v[t]]
            a *= arrs[t][Lv[t]][2 - v[t]]
        main += m
        anti += a
    return main, anti


for nm, L, k in (("L_9", L9, 2), ("L_27", L27, 3)):
    bad = 0
    for _ in range(500):
        gs = [rng.randint(-60, 60) for _ in range(k)]
        arrs = [rand_semimagic(g) for g in gs]
        tgt = math.prod(gs)
        m, a = diag_sums_from_arrays(L, arrs)
        if m != tgt or a != tgt:
            bad += 1
    check(f"Theorem 3.4 for {nm}: both diagonal sums = prod(gamma) "
          f"on 500 random semi-magic tuples", bad == 0)

# --------------------------------------------------------------------------
# Remark 3.5, EXHAUSTIVELY.
#
# The semi-magic arrays W (all row sums equal, all column sums equal, common
# value gamma(a)) form a free Z-module of rank 5: the coordinates are
# (a00, a01, a10, a11, gamma).  Both sides of the identity in Theorem 3.4 are
# MULTILINEAR in (a_1,...,a_k) -- the diagonal sums by inspection, and
# prod_i gamma(a_i) as a product of linear functionals in distinct arguments.
# A multilinear form vanishes identically on W^k iff it vanishes on every tuple
# of basis elements.  So evaluating both identities on the 5^k basis tuples
# DECIDES them for all semi-magic arrays.  This is a proof, not a sample.
# --------------------------------------------------------------------------
print("\n=== Theorem 3.5 (converse): exhaustive over GL_k(F_3), rank-5 basis ===")

SM_BASIS = [                       # e1..e4 span the zero-line-sum arrays
    [[1, 0, -1], [0, 0, 0], [-1, 0, 1]],
    [[0, 1, -1], [0, 0, 0], [0, -1, 1]],
    [[0, 0, 0], [1, 0, -1], [-1, 0, 1]],
    [[0, 0, 0], [0, 1, -1], [0, -1, 1]],
    [[0, 0, 1], [0, 0, 1], [1, 1, -1]],          # e5 has line sum 1
]
SM_GAMMA = [0, 0, 0, 0, 1]

check("each basis element is semi-magic with the stated line sum",
      all(all(sum(r) == g for r in E)
          and all(sum(E[i][j] for i in range(3)) == g for j in range(3))
          for E, g in zip(SM_BASIS, SM_GAMMA)))

_span_bad = 0
for _ in range(2000):
    g = rng.randint(-60, 60)
    a = rand_semimagic(g)
    co = [a[0][0], a[0][1], a[1][0], a[1][1], g]
    rec = [[sum(co[t] * SM_BASIS[t][i][j] for t in range(5)) for j in range(3)]
           for i in range(3)]
    if rec != a:
        _span_bad += 1
check("the 5 basis elements span the lattice of integer semi-magic arrays "
      "(2000 random arrays reconstructed)", _span_bad == 0)

_FLAT = [[E[i][j] for i in range(3) for j in range(3)] for E in SM_BASIS]


def identity_on_all_semimagic(L, k):
    """Decide whether BOTH diagonal identities hold for every semi-magic tuple,
    by testing basis tuples until one fails or all pass."""
    n = 3 ** k
    fm = [[0] * n for _ in range(k)]
    fa = [[0] * n for _ in range(k)]
    for vi in range(n):
        v = digits(vi, k)
        Lv = tuple(sum(L[r][c] * v[c] for c in range(k)) % 3 for r in range(k))
        for i in range(k):
            fm[i][vi] = 3 * Lv[i] + v[i]
            fa[i][vi] = 3 * Lv[i] + (2 - v[i])
    for tup in itertools.product(range(5), repeat=k):
        tgt = 1
        for j in tup:
            tgt *= SM_GAMMA[j]
        for f in (fm, fa):
            s = 0
            for vi in range(n):
                p = 1
                for i in range(k):
                    p *= _FLAT[tup[i]][f[i][vi]]
                    if p == 0:
                        break
                s += p
            if s != tgt:
                return False
    return True


def gl_k(k):
    out = []
    for entries in itertools.product(range(3), repeat=k * k):
        L = [list(entries[r * k:(r + 1) * k]) for r in range(k)]
        Mm = [row[:] for row in L]
        inv = True
        for col in range(k):
            piv = next((r for r in range(col, k) if Mm[r][col] % 3), None)
            if piv is None:
                inv = False
                break
            Mm[col], Mm[piv] = Mm[piv], Mm[col]
            iv = pow(Mm[col][col], -1, 3)
            Mm[col] = [(x * iv) % 3 for x in Mm[col]]
            for r in range(k):
                if r != col and Mm[r][col] % 3:
                    f = Mm[r][col]
                    Mm[r] = [(Mm[r][t] - f * Mm[col][t]) % 3 for t in range(k)]
        if inv:
            out.append(L)
    return out


for k in (2, 3):
    Ls = gl_k(k)
    mismatch = sum(1 for L in Ls
                   if satisfies_star(L, k) != identity_on_all_semimagic(L, k))
    nstar = sum(1 for L in Ls if satisfies_star(L, k))
    check(f"Theorem 3.5 at p=3, k={k}: (star) decides the identity on ALL semi-magic "
          f"arrays, for every one of the {len(Ls)} elements of GL_{k}(F_3) "
          f"(at most {5 ** k} basis tuples per map); {nstar} satisfy (star)",
          mismatch == 0)

# Cross-check against the archived count of affine reindexings at order 27:
# 480 linear maps x 27 translations = 12960.
check("k=3: 480 linear maps satisfying (star), i.e. 480*27 = 12960 affine ones",
      sum(1 for L in gl_k(3) if satisfies_star(L, 3)) == 480
      and 480 * 27 == 12960)

control("CONTROL: the identity holds on all semi-magic arrays for L = I_2 "
        "[I_2 violates (star)]",
        identity_on_all_semimagic([[1, 0], [0, 1]], 2))


# --------------------------------------------------------------------------
# Theorem 3.5 is stated for a GENERAL prime p, so verify it away from p = 3.
# Same basis argument: W has rank (p-1)^2 + 1, coordinates the entries
# a_{x,y} with x,y < p-1 together with gamma.
# --------------------------------------------------------------------------
print("\n=== Theorem 3.5 at p = 5 (and Corollary 3.8) ===")


def sm_basis_p(p):
    """Z-basis of the p x p integer semi-magic arrays, and their line sums."""
    def build(free, g):
        a = [[0] * p for _ in range(p)]
        for (x, y), val in free.items():
            a[x][y] = val
        for x in range(p - 1):
            a[x][p - 1] = g - sum(a[x][y] for y in range(p - 1))
        for y in range(p - 1):
            a[p - 1][y] = g - sum(a[x][y] for x in range(p - 1))
        a[p - 1][p - 1] = g - sum(a[p - 1][y] for y in range(p - 1))
        return a
    bas, gam = [], []
    for x in range(p - 1):
        for y in range(p - 1):
            bas.append(build({(x, y): 1}, 0))
            gam.append(0)
    bas.append(build({}, 1))
    gam.append(1)
    return bas, gam


def digits_p(i, k, p):
    d = []
    for _ in range(k):
        d.append(i % p)
        i //= p
    return tuple(reversed(d))


def star_p_k(L, k, p):
    for s in itertools.product(range(p), repeat=k):
        if not any(s):
            continue
        Lt = tuple(sum(L[r][c] * s[r] for r in range(k)) % p for c in range(k))
        if (frozenset(i for i, x in enumerate(Lt) if x)
                == frozenset(i for i, x in enumerate(s) if x)):
            return False
    return True


def identity_all_semimagic_p(L, k, p, bas, gam):
    n = p ** k
    flat = [[e[i][j] for i in range(p) for j in range(p)] for e in bas]
    fm = [[0] * n for _ in range(k)]
    fa = [[0] * n for _ in range(k)]
    for vi in range(n):
        v = digits_p(vi, k, p)
        Lv = tuple(sum(L[r][c] * v[c] for c in range(k)) % p for r in range(k))
        for i in range(k):
            fm[i][vi] = p * Lv[i] + v[i]
            fa[i][vi] = p * Lv[i] + (p - 1 - v[i])
    for tup in itertools.product(range(len(bas)), repeat=k):
        tgt = 1
        for j in tup:
            tgt *= gam[j]
        for f in (fm, fa):
            s = 0
            for vi in range(n):
                pr = 1
                for i in range(k):
                    pr *= flat[tup[i]][f[i][vi]]
                    if pr == 0:
                        break
                s += pr
            if s != tgt:
                return False
    return True


P5 = 5
bas5, gam5 = sm_basis_p(P5)
check(f"p=5: basis has rank (p-1)^2+1 = {(P5 - 1) ** 2 + 1}",
      len(bas5) == (P5 - 1) ** 2 + 1)
check("p=5: every basis element is semi-magic with the stated line sum",
      all(all(sum(r) == g for r in e)
          and all(sum(e[x][y] for x in range(P5)) == g for y in range(P5))
          for e, g in zip(bas5, gam5)))

gl2_5 = [[[e[0], e[1]], [e[2], e[3]]]
         for e in itertools.product(range(P5), repeat=4)
         if (e[0] * e[3] - e[1] * e[2]) % P5 != 0]
mis5 = sum(1 for L in gl2_5
           if star_p_k(L, 2, P5)
           != identity_all_semimagic_p(L, 2, P5, bas5, gam5))
nstar5 = sum(1 for L in gl2_5 if star_p_k(L, 2, P5))
check(f"Theorem 3.5 at p=5, k=2: (star) decides the identity for all "
      f"{len(gl2_5)} elements of GL_2(F_5) (at most {len(bas5) ** 2} basis tuples per map)",
      mis5 == 0)
check("Corollary 3.8 at p=5: NO L in GL_2(F_5) forces the identities for every "
      "semi-magic pair", nstar5 == 0)

# Proposition 3.7: satisfiable over F_p iff p <= 3 (k = 2)
print("\n=== Proposition 3.7: only p <= 3 ===")


def star_p(L, p):
    for s in itertools.product(range(p), repeat=2):
        if not any(s):
            continue
        Lt = tuple(sum(L[r][c] * s[r] for r in range(2)) % p for c in range(2))
        if (frozenset(i for i, x in enumerate(Lt) if x)
                == frozenset(i for i, x in enumerate(s) if x)):
            return False
    return True


for p in (2, 3, 5, 7, 11, 13):
    found = any(star_p([[e[0], e[1]], [e[2], e[3]]], p)
                for e in itertools.product(range(p), repeat=4)
                if (e[0] * e[3] - e[1] * e[2]) % p != 0)
    check(f"p = {p}: exists L in GL_2(F_p) satisfying (star) -> "
          f"{found} (expected {p <= 3})", found == (p <= 3))

print("\n=== Example 3.3: the reindexing is necessary ===")
plain = kron_lex(A_ex, B_ex)
g9 = 29322225
check("plain Kronecker product satisfies A A^T = gamma I",
      is_orthogonality_factor(plain) == g9)
check("plain Kronecker product main-diagonal square-sum = 89378208",
      sum(plain[i][i] ** 2 for i in range(9)) == 89378208)
check("plain Kronecker product antidiagonal square-sum = 13509612",
      sum(plain[i][8 - i] ** 2 for i in range(9)) == 13509612)
check("plain Kronecker product has 81 distinct entry squares", is_proper(plain))
control("CONTROL: zero matrix with zero scalar is Euler magic",
        is_euler_magic([[0, 0], [0, 0]], 0))
control("CONTROL: plain Kronecker product is Euler magic",
        is_euler_magic(plain, g9))

print("\n=== Theorem 4.1: order 9 ===")
M9_built = reindexed_product(L9, [A_ex, B_ex])
check("M_9 as printed equals M_{L_9}(A,B)", M9_built == M9_paper)
check("M_9 is Euler magic with gamma = 29322225", is_euler_magic(M9_paper, g9))
check("29322225 = 5415^2", 5415 ** 2 == g9 and 3249 * 9025 == g9)
check("M_9 is proper", is_proper(M9_paper))
check("M_9 is primitive (gcd of entries = 1)",
      math.gcd(*[abs(M9_paper[i][j]) for i in range(9) for j in range(9)]) == 1)

print("\n=== Theorem 5.1 / Table 1: orders 9, 27, 81, 243 ===")
for n, d in TABLE1.items():
    gs = [is_orthogonality_factor(A) for A in d["seeds"]]
    check(f"order {n}: seed constants = {d['gammas']}", gs == d["gammas"])
    check(f"order {n}: product of constants = {d['gamma']}",
          math.prod(gs) == d["gamma"])
    if d["root"] is not None:
        check(f"order {n}: gamma = {d['root']}^2", d["root"] ** 2 == d["gamma"])
    check(f"order {n}: {9 ** len(gs)} entry-square products pairwise distinct",
          distinct_products(d["seeds"]))

# Build orders 9, 27 and 81 outright and re-check Definition 1.1.
print("\n  building witnesses and re-checking Definition 1.1 directly:")
M27 = reindexed_product(L27, TABLE1[27]["seeds"])
check("order 27 witness is Euler magic and proper",
      is_euler_magic(M27, TABLE1[27]["gamma"]) and is_proper(M27))
s81 = TABLE1[81]["seeds"]
M81 = kron_lex(reindexed_product(L9, s81[0:2]), reindexed_product(L9, s81[2:4]))
check("order 81 witness is Euler magic and proper",
      is_euler_magic(M81, TABLE1[81]["gamma"]) and is_proper(M81))
control("CONTROL: order 81 built WITHOUT the reindexing (L = I) is Euler magic",
        is_euler_magic(kron_lex(reindexed_product([[1, 0], [0, 1]], s81[0:2]),
                                reindexed_product([[1, 0], [0, 1]], s81[2:4])),
                       TABLE1[81]["gamma"]))
control("CONTROL: M_9 with one entry perturbed is still Euler magic",
        is_euler_magic([[M9_paper[i][j] + (1 if (i, j) == (0, 0) else 0)
                         for j in range(9)] for i in range(9)], g9))
control("CONTROL: M_9 is Euler magic with the WRONG constant",
        is_euler_magic(M9_paper, g9 + 1))

print("\n=== Lemma 3.9: direct sums of reindexings ===")
L9L9 = direct_sum(L9, L9)
L27L9 = direct_sum(L27, L9)
check("L_9 (+) L_9 satisfies (star)", satisfies_star(L9L9, 4))
check("L_27 (+) L_9 satisfies (star)", satisfies_star(L27L9, 3 + 2))
check("M_{L9(+)L9}(A',B',C',D') = M_{L9}(A',B') (x) M_{L9}(C',D')",
      reindexed_product(L9L9, s81) == M81)
s243 = TABLE1[243]["seeds"]
check("M_{L27(+)L9}(A..E) = M_{L27}(A,B,C) (x) M_{L9}(D,E)",
      reindexed_product(L27L9, s243)
      == kron_lex(reindexed_product(L27, s243[0:3]),
                  reindexed_product(L9, s243[3:5])))
# (star) for a direct sum iff (star) for both summands
gl2 = []
for e in itertools.product(range(3), repeat=4):
    if (e[0] * e[3] - e[1] * e[2]) % 3 != 0:
        gl2.append([[e[0], e[1]], [e[2], e[3]]])
mis = sum(1 for La in gl2 for Lb in gl2
          if satisfies_star(direct_sum(La, Lb), 4)
          != (satisfies_star(La, 2) and satisfies_star(Lb, 2)))
check(f"(star) for L(+)L' iff (star) for both, on all {len(gl2)**2} pairs "
      f"in GL_2(F_3)^2", mis == 0)
control("CONTROL: L_9 (+) I_2 satisfies (star)  [I_2 violates it]",
        satisfies_star(direct_sum(L9, [[1, 0], [0, 1]]), 4))

print("\n  order 243 (built from a 27-fold and a 9-fold factor):")
s243 = TABLE1[243]["seeds"]
M243 = kron_lex(reindexed_product(L27, s243[0:3]),
                reindexed_product(L9, s243[3:5]))
check("order 243 witness is Euler magic", is_euler_magic(M243, TABLE1[243]["gamma"]))
check("order 243 witness is proper", is_proper(M243))

print("\n=== Proposition 7.1: orders 729 and 2187 (exact computation) ===")
for n, d in EXT.items():
    if n == 2187 and FAST:
        print("  [SKIP] order 2187 distinct-product check (--fast)")
        continue
    gs = [is_orthogonality_factor(A) for A in d["seeds"]]
    check(f"order {n}: all {len(gs)} seeds are orthogonality factors",
          all(g is not None for g in gs))
    check(f"order {n}: seed constants match those printed in Appendix A",
          gs == d["gammas"])
    check(f"order {n}: product of constants = gamma_{n}",
          math.prod(gs) == d["gamma"])
    check(f"order {n}: {9 ** len(gs)} entry-square products pairwise distinct",
          distinct_products(d["seeds"]))
    check(f"order {n}: each seed has 9 distinct entry squares",
          all(len({A[i][j] ** 2 for i in range(3) for j in range(3)}) == 9
              for A in d["seeds"]))

print("\n=== Section 7 bridge: 729 and 2187 as single reindexed products ===")


def dsum_many(*Ls):
    out = Ls[0]
    for L in Ls[1:]:
        out = direct_sum(out, L)
    return out


L729 = dsum_many(L9, L9, L9)
L2187 = dsum_many(L27, L9, L9)
check("L_9 (+) L_9 (+) L_9 in GL_6(F_3) satisfies (star)",
      satisfies_star(L729, 6))
check("L_27 (+) L_9 (+) L_9 in GL_7(F_3) satisfies (star)",
      satisfies_star(L2187, 7))
s729 = EXT[729]["seeds"]
M729 = reindexed_product(L729, s729)
check("order 729: M_{L9(+)L9(+)L9}(A1..A6) = M_{L9}(A1,A2) (x) M_{L9}(A3,A4) "
      "(x) M_{L9}(A5,A6)",
      M729 == kron_lex(kron_lex(reindexed_product(L9, s729[0:2]),
                                reindexed_product(L9, s729[2:4])),
                       reindexed_product(L9, s729[4:6])))
check("order 729: the resulting matrix is proper (531441 distinct entry squares)",
      is_proper(M729))
control("CONTROL: L_9 (+) L_9 (+) I_2 satisfies (star)",
        satisfies_star(dsum_many(L9, L9, [[1, 0], [0, 1]]), 6))

print("\n=== Appendix A remark: 243 tuple vs 2187 tuple ===")
t243, t2187 = TABLE1[243]["seeds"], EXT[2187]["seeds"]
check("first four constants agree",
      [is_orthogonality_factor(A) for A in t243[:4]]
      == [is_orthogonality_factor(A) for A in t2187[:4]])
check("factors 1, 3 and 4 coincide as matrices",
      t243[0] == t2187[0] and t243[2] == t2187[2] and t243[3] == t2187[3])
check("factor 2 does NOT coincide as a matrix", t243[1] != t2187[1])
check("factor 2 is equivalent modulo transpose / row-col perms / row-col signs",
      equiv_mod_symmetries(t243[1], t2187[1]))

print("\n=== Remark 3.10: the k=2 case is the classical MOLS pair ===")


def latin(f):
    return (all(len({f(x, y) for y in range(3)}) == 3 for x in range(3))
            and all(len({f(x, y) for x in range(3)}) == 3 for y in range(3)))


gl2 = [[[e[0], e[1]], [e[2], e[3]]]
       for e in itertools.product(range(3), repeat=4)
       if (e[0] * e[3] - e[1] * e[2]) % 3 != 0]
mols, stars, nz = [], [], []
for L in gl2:
    f = (lambda x, y, L=L: (L[0][0] * x + L[0][1] * y) % 3)
    g = (lambda x, y, L=L: (L[1][0] * x + L[1][1] * y) % 3)
    if latin(f) and latin(g) and len({(f(x, y), g(x, y))
                                      for x in range(3) for y in range(3)}) == 9:
        mols.append(L)
    if satisfies_star(L, 2):
        stars.append(L)
    if all(L[i][j] % 3 for i in range(2) for j in range(2)):
        nz.append(L)
check(f"over GL_2(F_3): (star)-maps, MOLS-inducing maps and invertible "
      f"all-nonzero maps are the SAME set of {len(stars)}",
      len(stars) == 8 and mols == stars == nz)
check("L_9 induces the classical order-3 MOLS pair printed in Remark 3.10",
      [[(L9[0][0] * x + L9[0][1] * y) % 3 for y in range(3)] for x in range(3)]
      == [[0, 1, 2], [1, 2, 0], [2, 0, 1]]
      and [[(L9[1][0] * x + L9[1][1] * y) % 3 for y in range(3)]
           for x in range(3)] == [[0, 1, 2], [2, 0, 1], [1, 2, 0]])

print("\n" + "=" * 70)
if controls:
    print("CONTROLS THAT DID NOT FIRE (the checks lack teeth):")
    for c in controls:
        print("   " + c)
if fails:
    print(f"FAILURES: {len(fails)}")
    for f in fails:
        print("   " + f)
    sys.exit(1)
if controls:
    sys.exit(2)
print("ALL CHECKS PASSED; all fault-injection controls fired.")
