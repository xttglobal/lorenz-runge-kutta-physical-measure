#!/usr/bin/env python3
# Copyright (c) 2026 XTT. Released under Apache 2.0 license as described in the file LICENSE.
"""Pieces of X̄_R over a window for a3_window.cpp: exact spline ranges (centre_curve.Curve), rounded outward to doubles.
usage: a3_window_prep.py <centre (dyadic p/2^k)> <half-width (p/2^k)> <npieces> <out>
Window W = [centre - hw, centre + hw]; piece k = [centre - hw + 2 hw k/n, ...]; all endpoints dyadic, exact in double."""
import sys, os
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from centre_curve import Curve, require
from a3_window_prep_lib import down, up

C, sha = Curve.read(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'centre_curve.txt'))
c, hw, n, out = Fr(sys.argv[1]), Fr(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
lo = c - hw
require(C.x0 <= lo and c + hw <= C.x1, 'window outside the domain of Y')
with open(out, 'w') as f:
    f.write(f"# centre_curve.txt sha256 {sha}\n# W = [{c - hw}, {c + hw}] = centre {c} +- {hw}, {n} pieces\n")
    for k in range(n):
        a, b = lo + 2 * hw * k / n, lo + 2 * hw * (k + 1) / n
        require(Fr(float(a)) == a and Fr(float(b)) == b, "piece ends must be exact doubles")
        y0, y1 = C.value_range(a, b); d0, d1 = C.deriv_range(a, b)
        f.write(f"{float(a)!r} {float(b)!r} {down(y0)!r} {up(y1)!r} {down(d0)!r} {up(d1)!r}\n")
print("wrote", out, n, "pieces; sha", sha)
