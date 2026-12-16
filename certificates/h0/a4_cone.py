# Copyright (c) 2026 XTT. Released under Apache 2.0 license as described in the file LICENSE.
"""(A4), part (a): a strong-stable cone at the Lorenz origin, and cl N inside {V < 1541}.

Tucker eigen-coordinates (as in a3_block.py, identity checked there in exact arithmetic):
    x1' = lu x1 - c x x3,  x2' = ls x2 + c x x3,  x3' = x y - b x3,   x = x1 + x2, y = K2 x1 + K3 x2.
Q4 = [-d, d]^3, V = diag(1, -k^2, 1), K = {x in Q4 : x^T V x <= 0} (the cone |x1|^2 + |x3|^2 <= k^2 x2^2).
Checks (mpmath interval, Q4 cut into n^3 boxes, M ranging over the interval hull of Df on each box):
  (C)  S = V M + M^T V + mu V is positive definite (Gershgorin lower bound > 0), mu = 10.
       For x in Q4, f(x) = A x with A = int_0^1 Df(sx) ds in the convex hull of Df over Q4 (f(0) = 0, Q4 convex), so
       along the backward flow d/dt (x^T V x) = -x^T (V A + A^T V) x = -x^T S x + mu x^T V x, which is < 0 where x^T V x = 0,
       x != 0: K is invariant under the backward flow while in Q4.
  (G)  on K, -x2'/x2 = -ls - c x x3 / x2 >= g > 0 with |x| <= (1 + k)|x2|, |x3| <= k|x2|, |x2| <= d: x2^2 grows backward.
  (N)  every cell of N (ResultFile cells and S-images) lies in {V_L < 1541}, V_L = x^2 + y^2 + (z - 38)^2, z = 27.
Controls that must fail: (C) with V = diag(1, +k^2, 1); (C) with the cone about the weak direction, V = diag(1, 1, -k^2).
usage: a4_cone.py d k n
"""
import sys, os
from fractions import Fraction as Fr
from mpmath import iv, mpf
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import a3_block as A
iv.prec = 120

def cone(d, V, n, mu):
    P = A.pieces(d, n)
    mmin = None
    for p in P:
        for q in P:
            for r in P:
                M = A.jac(p, q, r)
                Sm = [[V[i] * M[i][j] + M[j][i] * V[j] + (mu * V[i] if i == j else 0) for j in range(3)] for i in range(3)]
                for i in range(3):
                    lo = (Sm[i][i] - sum(abs(Sm[i][j]) for j in range(3) if j != i)).a
                    mmin = lo if mmin is None or lo < mmin else mmin
    return mmin

if __name__ == "__main__":
    d, k = Fr(sys.argv[1]), Fr(sys.argv[2]); n = int(sys.argv[3]); mu = iv.mpf(10)
    print(f"Q4 = [-{d},{d}]^3, kappa = {k}, mu = 10, n = {n}")
    kk = A.ex(k) ** 2
    m = cone(d, [iv.mpf(1), -kk, iv.mpf(1)], n, mu)
    okC = m > 0
    print(f"  (C) strong-stable cone, V = diag(1, -k^2, 1): Gershgorin lower bound {A.dn(m)}  {'ok' if okC else 'FAIL'}")
    # (G): -ls - c * x * x3 / x2 >= -ls - c (1 + k) k d
    g = (-A.LS - A.C * (1 + A.ex(k)) * A.ex(k) * A.ex(d)).a
    okG = g > 0
    print(f"  (G) backward growth rate of |x2| on K >= {A.dn(g)}  {'ok' if okG else 'FAIL'}")
    import nr_cells
    recs, NR = nr_cells.load_NR()
    cells = set(NR) | {(-u, -v) for (u, v) in NR}
    vmax = None
    for (u, v) in cells:
        x1 = iv.mpf([mpf(u - 1) / 256, mpf(u + 1) / 256])
        x2 = iv.mpf([mpf(v - 1) / 256, mpf(v + 1) / 256])
        x, y = x1 + x2, A.K2 * x1 + A.K3 * x2
        Vl = (x * x + y * y + iv.mpf(121)).b
        vmax = Vl if vmax is None or Vl > vmax else vmax
    okN = vmax < 1541
    print(f"  (N) {len(cells)} cells of N: max V_L <= {A.up(vmax)} (need < 1541)  {'ok' if okN else 'FAIL'}")
    print("checks:", "CERTIFIED" if okC and okG and okN else "NOT CERTIFIED")
    c1 = cone(d, [iv.mpf(1), kk, iv.mpf(1)], n, mu)
    c2 = cone(d, [iv.mpf(1), iv.mpf(1), -kk], n, mu)
    print(f"  control (C) V = diag(1, +k^2, 1): {A.dn(c1)} -> {'fails as required' if c1 <= 0 else 'UNEXPECTED PASS'}")
    print(f"  control (C) weak-direction cone V = diag(1, 1, -k^2): {A.dn(c2)} -> {'fails as required' if c2 <= 0 else 'UNEXPECTED PASS'}")
    ctrl = c1 <= 0 and c2 <= 0
    allok = okC and okG and okN and ctrl
    print("RESULT:", "CERTIFIED" if allok else "NOT CERTIFIED")
    sys.exit(0 if allok else 1)
