#!/usr/bin/env python3
# Copyright (c) 2026 XTT. Released under Apache 2.0 license as described in the file LICENSE.
"""(A2) window: the wedge containment by DESCENDING iteration.

The arc (S-reduced half-window image) lies in N_R (T1, connected, one side), runs from the box A_j to t^- (T box), and
its tangent at each point lies in the cone of every cell containing the point (A1, T1).  No N_R cone is vertical, so
the arc is a graph eta = phi(x) over [x_T, x_A] with phi'(x) in [s_lo(c) - Y'(x), s_hi(c) - Y'(x)] for a cell c of N_R
containing (x, phi(x)).
  sigma_0 := hull over ALL N_R cells c of (cone slopes of c) - Y'(x-range of c).  Then phi' in sigma_0 everywhere, so the
  arc lies in D(sigma_0) := W_A(sigma_0) ∩ W_T(sigma_0) (integrate from either end).
  sigma_{k+1} := hull over the N_R cells meeting the column cover of D(sigma_k) (as wedge() builds it; cells outside N_R
  are skipped, the arc is not in them).  The arc lies in D(sigma_k), hence phi' in sigma_{k+1}, hence the arc lies in
  D(sigma_{k+1}).  No first-exit argument is used.
Decides: whether the descending limit sigma_inf equals (is contained in) the sigma* of the certified window runs, so that
the certified columns contain the arcs.  Exact rationals throughout (a2_window helpers).
usage: python3 -I a2_wedge_desc.py   (uses the main engine's C0 map only for the end boxes A_j, as a2_window.py does)
"""
import os, sys, time
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import a2_window as W
B, G, tc, mp = W.B, W.G, W.tc, W.mp
CW, EQ = W.CW, W.EQ

def nr_cells_meeting(X0, X1, Y0, Y1):
    X, Y = W.ivfr(X0, X1), W.ivfr(Y0, Y1)
    bx1, bx2 = tc.lorenz_to_tucker(X, Y)
    ulo = int(mp.floor(bx1.a * 256)) - 2; uhi = int(mp.ceil(bx1.b * 256)) + 2
    vlo = int(mp.floor(bx2.a * 256)) - 2; vhi = int(mp.ceil(bx2.b * 256)) + 2
    return [(cu, cv) for cu in range(ulo | 1, uhi + 1, 2) for cv in range(vlo | 1, vhi + 1, 2)
            if (cu, cv) in G['NR'] and tc.cell_meets_box(cu, cv, X, Y)]

def hull(a, b):
    return (min(a[0], b[0]), max(a[1], b[1])) if a else b

def desc(Abox, Tbox, sig, tag):
    xlo, xhi = min(Abox[0], Tbox[0]), max(Abox[1], Tbox[1])
    k0, k1 = int(xlo // CW), int(-((-xhi) // CW)) - 1
    for it in range(60):
        new = None
        for k in range(k0, k1 + 1):
            x0, x1 = k * CW, (k + 1) * CW
            r = [(bx[2] + W.imul(sig, (x0 - bx[1], x1 - bx[0]))[0], bx[3] + W.imul(sig, (x0 - bx[1], x1 - bx[0]))[1]) for bx in (Abox, Tbox)]
            lo, hi = max(r[0][0], r[1][0]), min(r[0][1], r[1][1])
            if lo > hi:
                continue          # empty: no arc point in this column at this stage
            qe0, qe1 = int(lo // EQ), int(-((-hi) // EQ))
            ylo, yhi = G['cur'].value_range(x0, x1)
            cl = nr_cells_meeting(x0, x1, ylo + qe0 * EQ, yhi + qe1 * EQ)
            if cl:
                new = hull(new, W.slope_hull(cl, x0, x1))
        print('  %s iter %d: sigma [%.9f, %.9f] -> [%.9f, %.9f]' % (tag, it, float(sig[0]), float(sig[1]), float(new[0]), float(new[1])), flush=True)
        if new[0] <= sig[0] and new[1] >= sig[1]:
            return sig
        sig = (max(sig[0], new[0]), min(sig[1], new[1]))
    return sig

def main():
    t0 = time.time()
    B.init('main')
    # sigma_0 over all N_R cells, each with its own x-range
    s0 = None
    for c in G['NR']:
        x0, x1 = (Fr(c[0] + c[1] - 2, 256), Fr(c[0] + c[1] + 2, 256))
        x0, x1 = max(x0, G['cur'].x0), min(x1, G['cur'].x1)
        s0 = hull(s0, W.slope_hull([c], x0, x1))
    print('sigma_0 over all %d N_R cells: [%.9f, %.9f]' % (len(G['NR']), float(s0[0]), float(s0[1])))
    T, tl = W.tminus_box(); Tx = (T[0], T[1]) + W.eta_range(*T)
    ok = True
    for w in (W.W0, W.W1):
        ylo, yhi = G['cur'].value_range(w, w)
        img, why = B.capd(B.down(w), B.up(w), B.down(ylo), B.up(yhi))
        a, b, c, d = img
        red = img if d - a < 0 else [-b, -a, -d, -c]
        Ab = (red[0], red[1]) + W.eta_range(*red)
        sig_desc = desc(Ab, Tx, s0, 's=%s' % w)
        sig_run, cols = W.wedge(Ab, Tx)
        if os.environ.get('A2_CTRL'):     # control: the run's sigma shrunk by 1% must NOT contain the limit
            sig_run = (sig_run[0] * Fr(99, 100), sig_run[1] * Fr(99, 100))
        inside = sig_run is not None and sig_desc[0] >= sig_run[0] and sig_desc[1] <= sig_run[1]
        print('side s = %s: descending limit [%.9f, %.9f]; certified-run sigma [%.9f, %.9f]; contained: %s' %
              (w, float(sig_desc[0]), float(sig_desc[1]), float(sig_run[0]), float(sig_run[1]), inside), flush=True)
        ok &= inside
    print('total %.0fs' % (time.time() - t0))
    print('RESULT: %s' % ('CONTAINED (the certified columns contain the arcs)' if ok else 'NOT CONTAINED'))
    return 0 if ok else 1

if __name__ == '__main__':
    sys.exit(main())
