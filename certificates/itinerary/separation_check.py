#!/usr/bin/env python3
# Copyright (c) 2026 XTT. Released under Apache 2.0 license as described in the file LICENSE.
"""Step (iv): Tucker's N lies in {y < x} union {y > x}, the two parts exchanged by S(x,y,z) = (-x,-y,z).

Input: Tucker's ResultFile (pi.math.cornell.edu/~warwick/main/rodes/ResultFile), and his programs/vector_field.h
only through the formulas restated below. Usage:  python3 -I separation_check.py <ResultFile>

1. Coordinate change (exact, checked with sympy): Tucker's system (2) in (x1, x2, x3),
     x1' = E1 x1 - K1 (x1+x2) x3,  x2' = E2 x2 + K1 (x1+x2) x3,  x3' = E3 x3 + (x1+x2)(K2 x1 + K3 x2),
   with T = sqrt((S+1)^2 + 4 S (R-1)) = sqrt(1201), K1 = S/T, K2 = (S-1+T)/(2S), K3 = (S-1-T)/(2S),
   E1,2 = (-(S+1) +- T)/2, E3 = -B, is the Lorenz system under x = x1 + x2, y = K2 x1 + K3 x2, z = x3.
2. Each line "u v 8 ..." of ResultFile is the rectangle 2^-8 [u-1,u+1] x [v-1,v+1] in (x1, x2) on x3 = 27
   (validate.cc, GetAllInData: SCALE = 2^-8, Hull(x_in - 1, x_in + 1)); Tucker's N is the union of these and
   their images under (x1,x2) -> (-x1,-x2) (validate.cc, GetReturnList), which is S in these coordinates.
3. y - x = (K2-1) x1 + (K3-1) x2 = ((T-11) x1 - (T+11) x2)/20 is linear, so its sign on a rectangle is fixed
   iff it has the same strict sign at the four corners; with x1 = (u+-1)/256, x2 = (v+-1)/256 the sign of
   (T-11)(u+-1) - (T+11)(v+-1) = p + q T  (p, q integers) is decided exactly.
"""
import hashlib
import sys
from decimal import Decimal, getcontext

import sympy as sp


def require(ok, what):
    if not ok:
        print('SEPARATION FAILS:', what)
        sys.exit(1)


def sign_p_plus_qT(p, q, n=1201):
    """exact sign of p + q sqrt(n), n not a square"""
    if q == 0:
        return (p > 0) - (p < 0)
    if p == 0:
        return (q > 0) - (q < 0)
    if (p > 0) == (q > 0):
        return 1 if p > 0 else -1
    # opposite signs: compare p^2 with q^2 n
    d = p * p - q * q * n
    require(d != 0, 'p^2 = q^2 n')  # impossible, n is not a square
    return (1 if p > 0 else -1) if d > 0 else (1 if q > 0 else -1)


def check_coordinates():
    S, R, B = sp.Integer(10), sp.Integer(28), sp.Rational(8, 3)
    T = sp.sqrt((S + 1) ** 2 + 4 * S * (R - 1))
    require(sp.simplify(T - sp.sqrt(1201)) == 0, 'T != sqrt(1201)')
    K1, K2, K3 = S / T, (S - 1 + T) / (2 * S), (S - 1 - T) / (2 * S)
    E1, E2, E3 = (-(S + 1) + T) / 2, (-(S + 1) - T) / 2, -B
    x1, x2, x3 = sp.symbols("x1 x2 x3")
    tucker = sp.Matrix([E1 * x1 - K1 * (x1 + x2) * x3,
                        E2 * x2 + K1 * (x1 + x2) * x3,
                        E3 * x3 + (x1 + x2) * (K2 * x1 + K3 * x2)])
    Pm = sp.Matrix([[1, 1, 0], [K2, K3, 0], [0, 0, 1]])
    x, y, z = Pm * sp.Matrix([x1, x2, x3])
    lorenz = sp.Matrix([S * (y - x), R * x - y - x * z, x * y - B * z])
    diff = sp.simplify(Pm * tucker - lorenz)  # d/dt (x,y,z) = Pm d/dt (x1,x2,x3)
    ok = all(sp.expand(sp.radsimp(e)) == 0 for e in diff)
    yx = sp.simplify(sp.expand(y - x) - ((T - 11) * x1 - (T + 11) * x2) / 20)
    return ok and yx == 0


def main():
    getcontext().prec = 60      # differences of the decimal endpoints are exact at this precision
    path = sys.argv[1]
    raw = open(path, "rb").read()
    print("ResultFile sha256", hashlib.sha256(raw).hexdigest(), "bytes", len(raw))
    cc = check_coordinates()
    print("coordinate change x = x1 + x2, y = K2 x1 + K3 x2, z = x3 maps Lorenz to Tucker (2):", cc)
    pos = neg = mixed = 0
    pts = []
    angles = []
    for line in raw.decode().splitlines():
        f = line.split()
        if not f:
            continue
        u, v, lev = int(f[0]), int(f[1]), int(f[2])
        require(lev == 8, 'ResultFile cell format: ' + line[:40])
        pts.append((u, v))
        angles.append((Decimal(f[5]), Decimal(f[6])))   # sector endpoints a, b in degrees, exact decimals
        sg = {sign_p_plus_qT(-11 * (u + a) - 11 * (v + b), (u + a) - (v + b))
              for a in (-1, 1) for b in (-1, 1)}
        # (T-11)(u+a) - (T+11)(v+b) = [-11(u+a) - 11(v+b)] + [(u+a) - (v+b)] T
        if sg == {1}:
            pos += 1
        elif sg == {-1}:
            neg += 1
        else:
            mixed += 1
    # control that must fail: the same corner test against the line x = 0 (x = x1 + x2) must find
    # rectangles meeting it, since each arc of N runs across x = 0
    ctrl = sum(1 for u, v in pts if len({((u + a) + (v + b) > 0) - ((u + a) + (v + b) < 0)
                                          for a in (-1, 1) for b in (-1, 1)}) > 1)
    print("CONTROL: rectangles meeting the line x = 0 (must be > 0):", ctrl)
    print("rectangles", len(pts), "distinct", len(set(pts)))
    print("in {y > x}:", pos, " in {y < x}:", neg, " meeting y = x:", mixed)
    sym = sum((-u, -v) in set(pts) for u, v in pts)
    print("rectangles whose S-image is also listed:", sym)
    amin, bmax = min(a for a, b in angles), max(b for a, b in angles)
    wmin, wmax = min(b - a for a, b in angles), max(b - a for a, b in angles)
    sec = -45 < amin and bmax < 90 and wmin > 0
    print("sector endpoints (columns 6, 7): smallest a = %s, largest b = %s deg; openings b - a in [%s, %s] deg; "
          "all in (-45, 90) deg with a < b: %s" % (amin, bmax, wmin, wmax, sec))
    ok = cc and mixed == 0 and len(pts) == 7259 and len(set(pts)) == 7259 and sym == 0 and ctrl > 0 and sec
    print("SEPARATION", "HOLDS" if ok else "FAILS",
          "(N = F u S(F) splits as N_R = N cap {y<x}, N_L = N cap {y>x} = S(N_R))" if ok else "")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
