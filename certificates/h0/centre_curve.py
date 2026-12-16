#!/usr/bin/env python3
# Copyright (c) 2026 XTT. Released under Apache 2.0 license as described in the file LICENSE.
"""The centre curve y = Y(x): a uniform cubic B-spline (C^2) with dyadic knots and dyadic coefficients.

File format (centre_curve.txt):  line 1 'x0 <p/q>', line 2 'h <p/q>', line 3 'n <pieces>', then n + 3 lines,
coefficient c_k as an integer numerator over 2^E with 'E <E>' on line 4.  Domain [x0, x0 + n h].
On piece i (x in [x0 + i h, x0 + (i+1) h], u = (x - x0)/h - i in [0, 1]):
  Y  = [(1-u)^3 c_i + (3u^3 - 6u^2 + 4) c_{i+1} + (-3u^3 + 3u^2 + 3u + 1) c_{i+2} + u^3 c_{i+3}] / 6
  Y' = [-(1-u)^2 c_i + (3u^2 - 4u) c_{i+1} + (-3u^2 + 2u + 1) c_{i+2} + u^2 c_{i+3}] / (2h)
Exact evaluation with fractions.Fraction.
"""
import hashlib
from fractions import Fraction as Fr


def require(ok, what):
    if not ok:
        raise SystemExit('NOT CERTIFIED: ' + what)


class Curve:
    def __init__(self, x0, h, c):
        self.x0, self.h, self.c = Fr(x0), Fr(h), [Fr(v) for v in c]
        self.n = len(c) - 3
        self.x1 = self.x0 + self.n * self.h

    # ---- file
    @staticmethod
    def read(path):
        raw = open(path, 'rb').read()
        L = raw.decode().split('\n')
        kv = {}
        cs = []
        for line in L:
            f = line.split()
            if not f:
                continue
            if f[0] in ('x0', 'h', 'n', 'E'):
                kv[f[0]] = f[1]
            else:
                cs.append(int(f[0]))
        E = int(kv['E'])
        c = [Fr(k, 2 ** E) for k in cs]
        require(len(c) == int(kv['n']) + 3, 'centre_curve.txt: number of coefficients')
        return Curve(Fr(kv['x0']), Fr(kv['h']), c), hashlib.sha256(raw).hexdigest()

    # ---- exact pieces
    def piece_poly(self, i, deriv):
        """coefficients (in u, ascending) of Y (deriv 0) or Y' (deriv 1) on piece i, exact"""
        a, b, c, d = self.c[i:i + 4]
        if deriv == 0:
            # (1-u)^3 = 1 - 3u + 3u^2 - u^3
            p0 = a + 4 * b + c
            p1 = -3 * a + 3 * c
            p2 = 3 * a - 6 * b + 3 * c
            p3 = -a + 3 * b - 3 * c + d
            return [p0 / 6, p1 / 6, p2 / 6, p3 / 6]
        # -(1-u)^2 = -1 + 2u - u^2
        q0 = -a + c
        q1 = 2 * a - 4 * b + 2 * c
        q2 = -a + 3 * b - 3 * c + d
        k = 2 * self.h
        return [q0 / k, q1 / k, q2 / k]

    def deriv_range(self, xl, xh):
        """exact [min, max] of Y' over [xl, xh] (Fractions), xl, xh within the domain"""
        xl, xh = Fr(xl), Fr(xh)
        require(self.x0 <= xl <= xh <= self.x1, 'interval outside the domain of Y')
        i0 = int((xl - self.x0) // self.h)
        i1 = int((xh - self.x0) // self.h)
        i0 = min(i0, self.n - 1); i1 = min(i1, self.n - 1)
        lo = hi = None
        for i in range(i0, i1 + 1):
            ul = max(Fr(0), (xl - self.x0) / self.h - i)
            uh = min(Fr(1), (xh - self.x0) / self.h - i)
            if ul > uh:
                continue
            q0, q1, q2 = self.piece_poly(i, 1)
            pts = [ul, uh]
            if q2 != 0:
                uv = -q1 / (2 * q2)
                if ul < uv < uh:
                    pts.append(uv)
            for u in pts:
                val = q0 + q1 * u + q2 * u * u
                lo = val if lo is None or val < lo else lo
                hi = val if hi is None or val > hi else hi
        return lo, hi

    def value_range(self, xl, xh):
        """exact rational enclosure of Y over [xl, xh]: ends of each spline piece met if Y' has no sign change there
        (then it is the exact range), else ends -+ max|Y'| * width"""
        xl, xh = Fr(xl), Fr(xh)
        require(self.x0 <= xl <= xh <= self.x1, 'interval outside the domain of Y')
        i0 = min(int((xl - self.x0) // self.h), self.n - 1)
        i1 = min(int((xh - self.x0) // self.h), self.n - 1)
        lo = hi = None
        for i in range(i0, i1 + 1):
            ul = max(Fr(0), (xl - self.x0) / self.h - i)
            uh = min(Fr(1), (xh - self.x0) / self.h - i)
            if ul > uh:
                continue
            p = self.piece_poly(i, 0)
            # Y' on this piece in u: p1 + 2 p2 u + 3 p3 u^2; if it has no sign change on [ul, uh] the ends suffice
            q = self.piece_poly(i, 1)
            dlo, dhi = self._quad_range(q, ul, uh)
            ends = [p[0] + p[1] * u + p[2] * u * u + p[3] * u * u * u for u in (ul, uh)]
            if dlo < 0 < dhi:        # not monotone: mean-value bound, |Y'| <= max(|dlo|, |dhi|)
                M = max(-dlo, dhi) * (uh - ul) * self.h
                vals = [min(ends) - M, max(ends) + M]
            else:
                vals = ends
            for val in vals:
                lo = val if lo is None or val < lo else lo
                hi = val if hi is None or val > hi else hi
        return lo, hi

    @staticmethod
    def _quad_range(q, ul, uh):
        q0, q1, q2 = q
        pts = [ul, uh]
        if q2 != 0:
            uv = -q1 / (2 * q2)
            if ul < uv < uh:
                pts.append(uv)
        vals = [q0 + q1 * u + q2 * u * u for u in pts]
        return min(vals), max(vals)
