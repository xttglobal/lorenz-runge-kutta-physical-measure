# Copyright (c) 2026 XTT. Released under Apache 2.0 license as described in the file LICENSE.
"""(A3) item (i): isolating block Q = {|x1|,|x2|,|x3| <= eps} at the Lorenz origin, in Tucker's eigen-coordinates.

Lorenz (10, 28, 8/3). Exact change of variables x = x1 + x2, y = K2 x1 + K3 x2, z = x3, K2,3 = (9 +- sqrt1201)/20.
Then, with c = 10/sqrt(1201), lu = (-11+sqrt1201)/2, ls = (-11-sqrt1201)/2, b = 8/3:
    x1' = lu x1 - c x z,   x2' = ls x2 + c x z,   x3' = x y - b x3.
(Derivation: P = [[1,1],[K2,K3]], det P = K3 - K2 = -sqrt1201/10, P^-1 (0, -xz) = (-c xz, +c xz).) The script checks
this identity symbolically in sympy (as polynomials in x1, x2, x3), then works in mpmath interval arithmetic.

Checks (all interval, over the whole face / whole box, by subdividing into n^2 or n^3 pieces):
  F1  x1' > 0 on {x1 = +eps},  x1' < 0 on {x1 = -eps}           (exit faces)
  F2  x2' < 0 on {x2 = +eps},  x2' > 0 on {x2 = -eps}           (entry faces)
  F3  x3' < 0 on {x3 = +eps},  x3' > 0 on {x3 = -eps}           (entry faces)
  C   with V = diag(1, -g^2, -g^2): S = V M + M^T V is positive definite for every M in the interval hull of Df over
      each sub-box of Q (Gershgorin with interval bounds); m = min over sub-boxes of the Gershgorin lower bound.
Consequence (cone condition and Wazewski argument, written out in the accompanying paper): the points of Q whose forward
orbit stays in Q are a graph x1 = w(x2, x3) with |w(p) - w(q)| <= g |p - q|, they tend to 0, and every other point of
Q leaves Q through x1 = +-eps, transversally.
Generalised to Q = [-e,e] x [-e,e] x [-e3,e3] and V = diag(1, -a, -b); then |w(p) - w(q)|^2 <= a dx2^2 + b dx3^2.
The z-axis {x1 = x2 = 0} is invariant and tends to 0, so w(0, x3) = 0 and |w(x2, x3)| <= sqrt(a) |x2|.
Controls that must fail: C with V = diag(1, +a, +b); F1 with e3 = 40 (c * 2e * e3 > lu * e).
usage: a3_block.py e e3 a b N      (rationals p/q)
"""
import sys
from fractions import Fraction as Fr
import sympy as sp
from mpmath import iv, mpf
iv.prec = 120


def _dec(v, rounding):
    """the number v (an mpf) as a decimal string with 6 significant digits, rounded in the given direction"""
    from decimal import Decimal, Context
    from mpmath.libmp import to_rational
    p_, q_ = to_rational(mpf(v)._mpf_)
    q = Fr(int(p_), int(q_))
    return str(Context(prec=6, rounding=rounding).divide(Decimal(q.numerator), Decimal(q.denominator)))


def dn(v):          # printed lower bounds are rounded down
    return _dec(v, 'ROUND_FLOOR')


def up(v):          # printed upper bounds are rounded up
    return _dec(v, 'ROUND_CEILING')

def check_identity():
    s = sp.sqrt(1201)
    K2, K3 = (9 + s) / 20, (9 - s) / 20
    lu, ls, c, b = (-11 + s) / 2, (-11 - s) / 2, 10 / s, sp.Rational(8, 3)
    x1, x2, x3 = sp.symbols('x1 x2 x3')
    x, y, z = x1 + x2, K2 * x1 + K3 * x2, x3
    X, Y, Z = 10 * (y - x), 28 * x - y - x * z, x * y - b * z           # Lorenz in (x, y, z)
    d1, d2, d3 = lu * x1 - c * x * z, ls * x2 + c * x * z, x * y - b * x3  # the eigen-coordinate field to be checked
    # (x, y)' = P (x1, x2)': each difference must vanish as a polynomial in x1, x2, x3
    return all(sp.expand(sp.radsimp(e)) == 0 for e in (X - (d1 + d2), Y - (K2 * d1 + K3 * d2), Z - d3))

S = iv.sqrt(iv.mpf(1201))
K2, K3 = (9 + S) / 20, (9 - S) / 20
LU, LS, C, B = (-11 + S) / 2, (-11 - S) / 2, 10 / S, iv.mpf(8) / 3

def field(x1, x2, x3):
    x, y = x1 + x2, K2 * x1 + K3 * x2
    return LU * x1 - C * x * x3, LS * x2 + C * x * x3, x * y - B * x3

def jac(x1, x2, x3):
    x, y = x1 + x2, K2 * x1 + K3 * x2
    return [[LU - C * x3, -C * x3, -C * x],
            [C * x3, LS + C * x3, C * x],
            [y + K2 * x, y + K3 * x, -B]]

def ex(q):  # exact rational -> enclosing interval
    q = Fr(q)
    return iv.mpf(q.numerator) / q.denominator

def pieces(e, n):
    e = Fr(e)
    return [iv.mpf([ex(-e + 2 * e * k / n).a, ex(-e + 2 * e * (k + 1) / n).b]) for k in range(n)]

def faces(E3, n):
    """E3 = (e1, e2, e3) half-widths; returns the lower bound of the outward (comp 0) / inward (comps 1, 2) speed."""
    P = [pieces(e, n) for e in E3]
    worst = {}
    for comp in range(3):
        o = [k for k in range(3) if k != comp]
        for sgn in (+1, -1):
            lo = None
            for p in P[o[0]]:
                for q in P[o[1]]:
                    pt = [None] * 3; pt[comp] = sgn * ex(E3[comp]); pt[o[0]] = p; pt[o[1]] = q
                    v = field(*pt)[comp]
                    r = (sgn * v if comp == 0 else -sgn * v).a
                    lo = r if lo is None or r < lo else lo
            worst[(comp, sgn)] = lo
    return worst

def cone(E3, A, Bc, n, sign=-1):
    P = [pieces(e, n) for e in E3]
    V = [iv.mpf(1), sign * ex(A), sign * ex(Bc)]
    mmin = None
    for p in P[0]:
        for q in P[1]:
            for r3 in P[2]:
                M = jac(p, q, r3)
                Sm = [[V[i] * M[i][j] + M[j][i] * V[j] for j in range(3)] for i in range(3)]
                for i in range(3):
                    r = (Sm[i][i] - sum(abs(Sm[i][j]) for j in range(3) if j != i)).a   # rigorous lower endpoint
                    mmin = r if mmin is None or r < mmin else mmin
    return mmin

if __name__ == "__main__":
    e, e3, A, Bc = (Fr(sys.argv[k]) for k in range(1, 5))
    n = int(sys.argv[5])
    E3 = (e, e, e3)
    idok = check_identity()
    print("identity (exact, sympy, as polynomials):", idok)
    print(f"Q = [-{e},{e}] x [-{e},{e}] x [-{e3},{e3}], V = diag(1, -{A}, -{Bc}), subdivision n = {n} per edge")
    ok = idok
    w = faces(E3, n)
    names = {0: "F1 x1 exit", 1: "F2 x2 entry", 2: "F3 x3 entry"}
    for (comp, sgn), lo in sorted(w.items()):
        good = lo > 0; ok &= good
        print(f"  {names[comp]} face {'+' if sgn > 0 else '-'}: speed lower bound {dn(lo)}  {'ok' if good else 'FAIL'}")
    m = cone(E3, A, Bc, n)
    good = m > 0; ok &= good
    print(f"  C cone: Gershgorin lower bound for the least eigenvalue of V M + M^T V: m >= {dn(m)}  {'ok' if good else 'FAIL'}")
    print("checks:", "CERTIFIED" if ok else "NOT CERTIFIED")
    mc = cone(E3, A, Bc, n, sign=+1)
    print(f"  control C with V = diag(1, +a, +b): m >= {dn(mc)} -> {'fails as required' if mc <= 0 else 'UNEXPECTED PASS'}")
    wc = faces((e, e, Fr(40)), n)
    f1 = min(wc[(0, 1)], wc[(0, -1)])
    print(f"  control F1 with e3 = 40: min outward speed >= {dn(f1)} -> {'fails as required' if f1 <= 0 else 'UNEXPECTED PASS'}")
    ctrl = (mc <= 0) and (f1 <= 0)
    print("RESULT:", "CERTIFIED" if ok and ctrl else "NOT CERTIFIED")
    sys.exit(0 if ok and ctrl else 1)
