# Copyright (c) 2026 XTT. Released under Apache 2.0 license as described in the file LICENSE.
# interval check: x3' = x y - (8/3) x3 on {x3 = -1/4} ∩ Q, Q = [-1/100,1/100]^2 x [-1,1], Tucker coords
# x = x1 + x2, y = K2 x1 + K3 x2. Control: same at x3 = +1/4 must NOT be positive.
import sys
from mpmath import iv
iv.prec = 120
S = iv.sqrt(iv.mpf(1201)); K2 = (9 + S)/20; K3 = (9 - S)/20
e = iv.mpf(1)/100
def lo(x3, n=8):
    m = None
    for i in range(n):
        for j in range(n):
            x1 = iv.mpf([(-e + 2*e*i/n).a, (-e + 2*e*(i+1)/n).b]); x2 = iv.mpf([(-e + 2*e*j/n).a, (-e + 2*e*(j+1)/n).b])
            x, y = x1 + x2, K2*x1 + K3*x2
            v = x*y - iv.mpf(8)/3*x3
            m = v.a if m is None or v.a < m else m
    return m
# also the single whole-face box (no subdivision)
x1 = iv.mpf([-e.a, e.b]); x2 = x1; x, y = x1 + x2, K2*x1 + K3*x2
w, sub, ctrl = (x*y + iv.mpf(2)/3).a, lo(-iv.mpf(1)/4), lo(iv.mpf(1)/4)
print("whole box  x3' on x3=-1/4 >=", w)
print("subdivided x3' on x3=-1/4 >=", sub)
print("control    x3' on x3=+1/4 >=", ctrl, "(must be <= 0)")
ok = w > 0 and sub > 0 and ctrl <= 0
print("RESULT:", "CERTIFIED" if ok else "NOT CERTIFIED")
sys.exit(0 if ok else 1)
