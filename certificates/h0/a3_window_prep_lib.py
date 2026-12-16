# Copyright (c) 2026 XTT. Released under Apache 2.0 license as described in the file LICENSE.
"""Outward rounding of exact rationals to doubles (shared by the (A3) scripts)."""
import math
from fractions import Fraction as Fr
def down(q):
    f = float(q)
    while Fr(f) > q: f = math.nextafter(f, -math.inf)
    return f
def up(q):
    f = float(q)
    while Fr(f) < q: f = math.nextafter(f, math.inf)
    return f
