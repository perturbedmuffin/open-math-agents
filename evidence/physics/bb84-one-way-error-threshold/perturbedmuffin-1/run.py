#!/usr/bin/env python3
"""Certified enclosure of the BB84 one-way error threshold p*.

Prints, on the last line, a JSON interval [lo, hi] with exact decimal endpoints that
provably contains p* = sup{p in [0,1/2] : r(p) > 0}.

  lower endpoint  0.1240   : r(0.1240) > 0, proved here by interval arithmetic with
                             branch and bound over the admissible Bell-diagonal states,
                             using the Devetak-Winter one-way rate with noisy preprocessing
                             (Renner-Gisin-Kraus 2005).
  upper endpoint  0.1464467: for every p >= (2-sqrt 2)/4 = 0.14644660940... an admissible
                             state is symmetric extendible, so no one-way key exists
                             (Moroder-Curty-Lutkenhaus 2006).  The symmetric-extendibility
                             test is verified here in exact rational arithmetic.

Everything printed to stdout except the last line is progress; the mathematics is in README.md.
"""

import json
import sys
from fractions import Fraction

from mpmath import iv

iv.prec = 200  # bits of working precision for the interval arithmetic

# ----------------------------------------------------------------------------- parameters
P_LO = Fraction(124, 1000)          # the error rate whose positive rate we certify
U = Fraction(2234, 5000)            # noisy-preprocessing flip probability used at P_LO
P_HI = Fraction(1464467, 10 ** 7)   # > (2 - sqrt 2)/4, the symmetric-extendibility bound
MAX_BOXES = 400000                  # branch-and-bound budget
MIN_WIDTH = Fraction(1, 10 ** 14)   # refuse to split further than this

LOG2 = iv.log(iv.mpf(2))
# 1/e = 0.36787944117144232...  (a rational bracket, used only to decide whether an
# interval may contain the maximum of -x log2 x; widening it can only lose tightness)
E_LO = Fraction(367879441, 10 ** 9)
E_HI = Fraction(367879442, 10 ** 9)
# max of -x log2 x on [0,1] is log2(e)/e, attained at x = 1/e
MAXF = (iv.mpf(1) / iv.exp(iv.mpf(1))) * (iv.mpf(1) / LOG2)


def ivf(q):
    """A point interval containing the rational q."""
    return iv.mpf(q.numerator) / iv.mpf(q.denominator)


def nonneg(X):
    """Clamp the lower end of X at 0 (used where the exact value is provably >= 0)."""
    lo = X.a if X.a > 0 else iv.mpf(0).a
    return iv.mpf([lo, X.b if X.b > 0 else iv.mpf(0).b])


def unit(X):
    """Clamp X into [0,1] (every probability weight and eigenvalue here lies in [0,1])."""
    lo = X.a if X.a > 0 else iv.mpf(0).a
    hi = X.b if X.b < 1 else iv.mpf(1).b
    if hi < lo:
        hi = lo
    return iv.mpf([lo, hi])


def _f_at(v):
    """Interval enclosure of -v*log2(v) at a single mpf point v in [0,1] (f(0) = 0)."""
    if v <= 0:
        return iv.mpf(0)
    x = iv.mpf([v, v])
    return -(x * iv.log(x)) / LOG2


def f_enclose(X):
    """Interval enclosure of { -x log2 x : x in X }, X an interval inside [0,1].

    -x log2 x is concave on [0,1] with f(0) = f(1) = 0, so its minimum over a
    subinterval is attained at an endpoint and its maximum either at an endpoint or
    at the interior point 1/e.
    """
    lo_end, hi_end = X.a, X.b
    fa, fb = _f_at(lo_end), _f_at(hi_end)
    lo = min(fa.a, fb.a)
    if lo < 0:
        lo = iv.mpf(0).a  # f >= 0 on [0,1]
    # does X possibly contain 1/e ?
    if lo_end <= float(E_HI) and hi_end >= float(E_LO):
        hi = MAXF.b
    else:
        hi = max(fa.b, fb.b)
    return iv.mpf([lo, hi])


def rate_interval(p, u, t_lo, t_hi):
    """Interval enclosure of the one-way key rate r(p, u, q_Y) for q_Y in [t_lo, t_hi].

    The admissible Bell-diagonal state has Pauli weights
        lam = (q_I, q_X, q_Y, q_Z) = (1 - 2p + t, p - t, t, p - t),  t = q_Y in [0, p],
    Eve holds its purification, Alice measures Z and flips the outcome with probability u
    to obtain the key variable V.  Then
        r = 1 + S(M(u)) - H(lam) - h(p*u),      p*u = p(1-u) + u(1-p),
    where M(u) = (1-u) rho_E^0 + u rho_E^1 is block diagonal with blocks
        [[x, (1-2u) sqrt(xy)], [(1-2u) sqrt(xy), y]]   for (x,y) = (q_I, q_Z) and (q_X, q_Y),
    i.e. eigenvalues (x+y)/2 +- sqrt(((x-y)/2)^2 + (1-2u)^2 x y).
    """
    P = ivf(p)
    T = iv.mpf([ivf(t_lo).a, ivf(t_hi).b])   # contains every rational in [t_lo, t_hi]
    g = ivf((1 - 2 * u) ** 2)

    a = unit(1 - 2 * P + T)    # q_I
    b = unit(P - T)            # q_X = q_Z
    d = unit(T)                # q_Y

    rho_a = iv.sqrt(nonneg(((1 - 3 * P + 2 * T) / 2) ** 2 + g * a * b))
    rho_b = iv.sqrt(nonneg(((P - 2 * T) / 2) ** 2 + g * b * d))
    eigs = [(1 - P) / 2 + rho_a, (1 - P) / 2 - rho_a, P / 2 + rho_b, P / 2 - rho_b]
    lams = [a, b, b, d]

    pu = p * (1 - u) + u * (1 - p)
    h_pu = f_enclose(iv.mpf([ivf(pu).a, ivf(pu).b])) + f_enclose(
        iv.mpf([ivf(1 - pu).a, ivf(1 - pu).b])
    )

    s_eig = iv.mpf(0)
    for e in eigs:
        s_eig = s_eig + f_enclose(unit(e))
    s_lam = iv.mpf(0)
    for l in lams:
        s_lam = s_lam + f_enclose(unit(l))

    return 1 + s_eig - s_lam - h_pu


def certify_lower(p, u):
    """Prove r(p) = inf over admissible states > 0 by branch and bound on q_Y in [0, p]."""
    stack = [(Fraction(0), p)]
    boxes = 0
    worst = None
    while stack:
        t_lo, t_hi = stack.pop()
        boxes += 1
        if boxes > MAX_BOXES:
            return False, "branch-and-bound budget exhausted", worst
        r = rate_interval(p, u, t_lo, t_hi)
        if r.a > 0:
            if worst is None or r.a < worst:
                worst = r.a
            continue
        if t_hi - t_lo < MIN_WIDTH:
            return False, f"no positive lower bound on [{t_lo}, {t_hi}]", worst
        mid = (t_lo + t_hi) / 2
        stack.append((t_lo, mid))
        stack.append((mid, t_hi))
        if boxes % 20000 == 0:
            print(f"  ... {boxes} boxes, {len(stack)} pending", file=sys.stderr)
    return True, f"{boxes} boxes", worst


def certify_upper(p):
    """Symmetric extendibility of the admissible state with q_Y = p^2, in exact arithmetic.

    For a Bell-diagonal two-qubit state rho_AB one has rho_B = I/2, so tr(rho_B^2) = 1/2,
    and the two-qubit symmetric-extension criterion of Chen, Ji, Kribs, Lutkenhaus and Zeng
    (PRA 90, 032318 (2014)),
        tr(rho_B^2) >= tr(rho_AB^2) - 4 sqrt(det rho_AB),
    becomes, for lam = ((1-p)^2, p(1-p), p^2, p(1-p)) (det = p^4 (1-p)^4),
        sum lam_i^2 - 4 p^2 (1-p)^2 = (1-2p)^2 <= 1/2.
    Both sides are rational, so the test below is exact; it holds for every p >= (2-sqrt2)/4.
    """
    lam = [(1 - p) ** 2, p * (1 - p), p * p, p * (1 - p)]
    assert sum(lam) == 1 and all(x >= 0 for x in lam), "the state must be admissible"
    sq = sum(x * x for x in lam)
    root_det = p * p * (1 - p) * (1 - p)          # sqrt(det) is rational here
    lhs = sq - 4 * root_det
    assert lhs == (1 - 2 * p) ** 2, "algebraic simplification check"
    return lhs <= Fraction(1, 2), lhs


def main():
    print(f"BB84 one-way threshold: certifying r({P_LO}) > 0 with preprocessing u = {U}", file=sys.stderr)
    ok, info, worst = certify_lower(P_LO, U)
    print(f"  lower bound: {'PROVED' if ok else 'FAILED'} ({info}); "
          f"smallest certified rate margin {worst}", file=sys.stderr)
    if not ok:
        print("lower bound not certified", file=sys.stderr)
        raise SystemExit(1)

    ok_u, lhs = certify_upper(P_HI)
    print(f"  upper bound: symmetric-extendibility test at p = {P_HI} gives "
          f"(1-2p)^2 = {float(lhs):.12f} <= 1/2 : {ok_u}", file=sys.stderr)
    if not ok_u:
        print("upper bound not certified", file=sys.stderr)
        raise SystemExit(1)

    print(json.dumps({"interval": ["0.1240", "0.1464467"]}))


if __name__ == "__main__":
    main()
