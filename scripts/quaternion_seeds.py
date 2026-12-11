"""Quaternion factors from the original tensor verification archive.

Q and seeds are copied verbatim from work/scripts/order81_build.py.
The source member and its SHA-256 are recorded in VERIFICATION-PROVENANCE.md.
"""
from functools import reduce
from itertools import product
from math import gcd


def Q(a, b, c, d):
    return [
        [a*a + b*b - c*c - d*d, 2*(b*c - a*d),         2*(b*d + a*c)],
        [2*(b*c + a*d),         a*a - b*b + c*c - d*d, 2*(c*d - a*b)],
        [2*(b*d - a*c),         2*(c*d + a*b),         a*a - b*b - c*c + d*d],
    ]


def seeds(B=12):
    out = {}
    for a, b, c, d in product(range(0, B+1), range(-B, B+1), range(-B, B+1),
                              range(-B, B+1)):
        if (a, b, c, d) == (0, 0, 0, 0):
            continue
        M = Q(a, b, c, d)
        flat = [x for r in M for x in r]
        g0 = reduce(gcd, [abs(x) for x in flat])
        if g0 == 0:
            continue
        M = [[x // g0 for x in r] for r in M]
        if len({x*x for r in M for x in r}) != 9:
            continue
        gam = sum(x*x for x in M[0])
        key = (gam, tuple(sorted(abs(x) for r in M for x in r)))
        if key not in out:
            out[key] = (gam, M)
    return sorted(out.values(), key=lambda t: t[0])
