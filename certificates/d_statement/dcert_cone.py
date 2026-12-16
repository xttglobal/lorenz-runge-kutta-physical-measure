#!/usr/bin/env python3
# Copyright (c) 2026 XTT. Released under Apache 2.0 license as described in the file LICENSE.
"""(D), part (c) item 2: the narrow cone K^u_j = {|du| >= kappa |dv|} on D_j is mapped by DP into the interior of
Tucker's cone C(r') of every cell r' of N meeting [P](piece), for every piece of D_j and every A in [DP](piece).

usage: python3 -I dcert_cone.py <kappa> <rotate_deg> <cD_j.json> [<cD_j.json> ...]
  kappa       the cone parameter (control: 0 must fail)
  rotate_deg  0 for the check; the control rotates every Tucker cone by this many degrees (10 must fail)

Input: the JSON written by `capd_dcert ... c j alpha H nsub nsubv out` (interval [DP] and [P] per piece, frame
e_u, e_s of D_j in Lorenz coordinates, r_h, alpha, H, the Liouville enclosure of det DP).  Tucker's cones:
tucker_cone.py.  Interval arithmetic: mpmath iv (40 digits); every number read from the
JSON is a double printed with 17 significant digits, widened here by 4e-16 relative (plus 1e-300) outward.

Checked: the u- and v-intervals of the pieces form a grid that covers D_j = [-alpha, alpha] x [-H, H], consecutive
intervals sharing an endpoint (the endpoints are compared as the doubles printed in the JSON); and, for each piece Q and w_+- = [DP](Q) (kappa e_u +- e_s):
  1. [P](Q) lies in N (tucker_cone.rects_meeting, separating-axis test; every cell that may meet is a cell of N),
     and every such cell is in the closed-cell list of capd_dcert (cross-check of the two N tests);
  2. for every such cell r': the Tucker x1-component d1 of w_+ and of w_- excludes 0 and has the same sign for both
     (both in one nappe, so the convex cone they span, which is A K^u, lies in that nappe), and the slope
     d2/d1 of both lies in [tan(a + m), tan(b - m)], m = 1e-9 deg: A K^u \\ {0} lies in the interior of C(r');
  3. det DP(w) > 0 on Q (Liouville enclosure from capd_dcert; the enclosure of det over the interval matrix is
     reported, it contains 0 at these widths and is not used);
  4. alpha > r_h + kappa (H + r_h).
The last line is CERTIFIED or NOT CERTIFIED: <first failure>.
"""
import json
import os
import sys

from mpmath import iv, mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tucker_cone as tc

iv.dps = 40
mp.dps = 40
REL = iv.mpf('4e-16')
TINY = iv.mpf('1e-300')
M_DEG = iv.mpf('1e-9')


def ivw(x):
    """a double printed with 17 digits (or an [lo, hi] pair) -> enclosing interval, widened outward"""
    if isinstance(x, list):
        lo, hi = iv.mpf(repr(x[0])), iv.mpf(repr(x[1]))
    else:
        lo = hi = iv.mpf(repr(x))
    lo = lo - abs(lo) * REL - TINY
    hi = hi + abs(hi) * REL + TINY
    return iv.mpf([lo.a, hi.b])


def main():
    kappa = iv.mpf(sys.argv[1])
    rot = iv.mpf(sys.argv[2])
    recs = tc.load()
    first_fail = None
    def fail(msg):
        nonlocal first_fail
        print('FAIL:', msg)
        if first_fail is None:
            first_fail = msg
    print('kappa = %s, cone rotation = %s deg, interior margin %s deg' % (sys.argv[1], sys.argv[2], M_DEG))
    for fn in sys.argv[3:]:
        d = json.load(open(fn))
        j = d['j']
        fu = (ivw(d['e_u'][0]), ivw(d['e_u'][1]))
        fs = (ivw(d['e_s'][0]), ivw(d['e_s'][1]))
        alpha, H, rh = ivw(d['alpha']), ivw(d['H']), ivw(d['r_h'])
        ineq = alpha - rh - kappa * (H + rh)
        print('\n%s: j = %d (leaf of %s), engine %s, alpha %s, H %s, r_h %s' % (fn, j, d['leaf_of'], d['engine'],
              d['alpha'], d['H'], d['r_h']))
        print('  alpha - r_h - kappa (H + r_h) in [%.10e, %.10e]' % (float(mp.mpf(ineq.a)), float(mp.mpf(ineq.b))))
        if not ineq.a > 0:
            fail('j=%d alpha <= r_h + kappa (H + r_h)' % j)
        # the pieces Q: their u- and v-intervals must form a grid with shared endpoints covering [-alpha, alpha] x [-H, H]
        qs = [q for q in d['pieces'] if q['piece'] >= 0]
        us = sorted({tuple(q['u']) for q in qs})
        vs = sorted({tuple(q['v']) for q in qs})
        grid = (len(qs) == len(us) * len(vs) and {(tuple(q['u']), tuple(q['v'])) for q in qs} == {(u, v) for u in us for v in vs}
                and us[0][0] == -d['alpha'] and us[-1][1] == d['alpha'] and vs[0][0] == -d['H'] and vs[-1][1] == d['H']
                and all(us[i][1] == us[i + 1][0] for i in range(len(us) - 1))
                and all(vs[i][1] == vs[i + 1][0] for i in range(len(vs) - 1)) and all(a <= b for a, b in us + vs))
        print('  pieces Q: %d x %d grid with shared endpoints covering [-alpha, alpha] x [-H, H]: %s'
              % (len(us), len(vs), grid))
        if not grid:
            fail('j=%d the pieces do not cover D_j' % j)
        worst = None
        ncells = 0
        for q in d['pieces']:
            if q['piece'] < 0:
                continue                      # the whole-D hull is reported only; the pieces cover D_j
            A = [[ivw(q['DP'][0][0]), ivw(q['DP'][0][1])], [ivw(q['DP'][1][0]), ivw(q['DP'][1][1])]]
            Px, Py = ivw(q['P'][0]), ivw(q['P'][1])
            dl = ivw(q['det_liouville'])
            if not dl.a > 0:
                fail('j=%d piece %d det DP not > 0' % (j, q['piece']))
            L, inN = tc.rects_meeting(recs, Px, Py)
            if not inN or not L:
                fail('j=%d piece %d [P] not in N (tucker_cone test)' % (j, q['piece']))
            capd_cells = {(c[0], c[1]) for c in q['cells'] if c[2] != 0}
            if not all(r['cell'] in capd_cells for r in L):
                fail('j=%d piece %d cell lists disagree' % (j, q['piece']))
            ws = []
            for sg in (1, -1):
                vx = kappa * fu[0] + sg * fs[0]
                vy = kappa * fu[1] + sg * fs[1]
                ws.append((A[0][0] * vx + A[0][1] * vy, A[1][0] * vx + A[1][1] * vy))
            d1s, sl = [], []
            for w in ws:
                d1, d2 = tc.lorenz_to_tucker(w[0], w[1])
                if d1.a <= 0 <= d1.b:
                    d1s.append(None)
                    sl.append(None)
                else:
                    d1s.append(1 if d1.a > 0 else -1)
                    sl.append(d2 / d1)
            if None in d1s:
                fail('j=%d piece %d: an image edge vector meets the Tucker-vertical line (direction undetermined)'
                     % (j, q['piece']))
                continue
            if d1s[0] != d1s[1]:
                fail('j=%d piece %d: the two image edge vectors are in opposite nappes' % (j, q['piece']))
                continue
            for r in L:
                ncells += 1
                a = (iv.mpf(r['rec']['a']) + rot + M_DEG) * tc.DEG
                b = (iv.mpf(r['rec']['b']) + rot - M_DEG) * tc.DEG
                lo, hi = iv.tan(a).b, iv.tan(b).a
                for k, s in enumerate(sl):
                    ok = s.a > lo and s.b < hi
                    th_lo = float(mp.atan(s.a) * 180 / mp.pi)
                    th_hi = float(mp.atan(s.b) * 180 / mp.pi)
                    m = min(th_lo - float(r['rec']['a']) - float(rot), float(r['rec']['b']) + float(rot) - th_hi)
                    worst = m if worst is None else min(worst, m)
                    if not ok:
                        fail('j=%d piece %d cell %s edge %s: image angle [%.4f, %.4f] deg not in the interior of '
                             '[%s, %s] (+ %s) deg' % (j, q['piece'], r['cell'], '+-'[k], th_lo, th_hi,
                                                     r['rec']['a'], r['rec']['b'], sys.argv[2]))
            print('  piece %2d u %s v %s: [P] cells %s; det DP (Liouville) [%.6e, %.6e], over the interval matrix %s'
                  % (q['piece'], q['u'], q['v'], [r['cell'] for r in L], float(dl.a), float(dl.b), q['det_hull']))
        print('  j=%d: %d (piece, cell) pairs; worst angular margin of the image edge lines inside the cones: %.4f deg'
              % (j, ncells, worst if worst is not None else float('nan')))
    if first_fail is None:
        print('CERTIFIED')
        return 0
    print('NOT CERTIFIED: first failure at', first_fail)
    return 1


if __name__ == '__main__':
    sys.exit(main())
