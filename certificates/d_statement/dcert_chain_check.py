#!/usr/bin/env python3
# Copyright (c) 2026 XTT. Released under Apache 2.0 license as described in the file LICENSE.
"""Second check of a chain file of capd_dcert (stage chain), independent of its C++ N test.

usage: python3 -I dcert_chain_check.py <oddside L|R> <chainfile> [<chainfile> ...]

For every box of every chain: the box lies in N by tucker_cone.rects_meeting (a separating-axis test written
separately from capd_dcert's closed-cell test), xy - 72 < 0 (downward transversal on z = 27), and y - x has the
sign of the itinerary (oddside after odd k, the other side after even k); the boxes i = 0 .. n-1 are all present,
each with nP returns, and the parameter intervals [u_i, u_{i+1}] are contiguous, the first starting at s_lo and the
last ending at s_hi of the D line for j in dcert_params.txt (the chain covers the whole range [s_lo, s_hi]).
Control that must fail: every box moved onto the line y = x (x, y replaced by their mean) is rejected by the N test.
Endpoints are doubles printed with 17 digits; they are widened by 1e-15 relative outward.
"""
import os
import sys
from mpmath import iv, mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tucker_cone as tc

iv.dps = 30
HERE = os.path.dirname(os.path.abspath(__file__))


def param_ranges(path=os.path.join(HERE, 'dcert_params.txt')):
    """{j: (s_lo, s_hi)} from the D lines of the parameter file, as doubles"""
    out = {}
    for line in open(path):
        f = line.split()
        if f and f[0] == 'D':
            out[int(f[1])] = (float(f[12]), float(f[13]))
    return out


def w(lo, hi):
    lo, hi = iv.mpf(lo), iv.mpf(hi)
    e = iv.mpf('1e-15')
    return iv.mpf([(lo - abs(lo) * e - iv.mpf('1e-300')).a, (hi + abs(hi) * e + iv.mpf('1e-300')).b])


def main():
    odd = sys.argv[1]
    even = 'R' if odd == 'L' else 'L'
    recs = tc.load()
    rng = param_ranges()
    allok = True
    first = None
    for fn in sys.argv[2:]:
        steps, finals = {}, {}
        nP = j = None
        for line in open(fn):
            f = line.split()
            if not f:
                continue
            if f[0] == '#':
                for t in f:
                    if t.startswith('nP='):
                        nP = int(t[3:])
                    if t.startswith('j='):
                        j = int(t[2:])
            elif f[0] == 'S':
                steps.setdefault(int(f[1]), []).append((int(f[2]), f[3], f[4], f[5], f[6]))
            elif f[0] == 'F':
                finals[int(f[1])] = (f[2], f[3])
        n = len(finals)
        ok = sorted(finals) == list(range(n)) and all(len(steps.get(i, [])) == nP for i in range(n))
        ok &= all(finals[i][1] == finals[i + 1][0] for i in range(n - 1))
        ends = n > 0 and j in rng and (float(finals[0][0]), float(finals[n - 1][1])) == rng[j]
        ok &= ends
        if not ok and first is None:
            first = '%s: boxes or parameter intervals' % fn.split('/')[-1]
        print('%s: %d boxes, %d returns each, contiguous from s_lo to s_hi of dcert_params.txt (j = %s): %s'
              % (fn, n, nP, j, ok))
        bad, ctrl_rej, nbox = 0, 0, 0
        for i in range(n):
            for (k, xl, xh, yl, yh) in steps[i]:
                X, Y = w(xl, xh), w(yl, yh)
                L, inN = tc.rects_meeting(recs, X, Y)
                q = X * Y - 72
                d = Y - X
                want = odd if k % 2 else even
                why = [w for w, g in (('not in N', inN and len(L) > 0), ('transversality', q.b < 0),
                                      ('side', (d.a > 0) if want == 'L' else (d.b < 0))) if not g]
                nbox += 1
                if why:
                    bad += 1
                    if first is None:
                        first = '%s box %d step %d %s' % (fn.split('/')[-1], i, k, ' '.join(why))
                    if bad <= 3:
                        print('  FAIL box %d step %d: %s' % (i, k, ' '.join(why)))
                m = (X + Y) / 2
                _, cin = tc.rects_meeting(recs, m, m)
                ctrl_rej += (not cin)
        print('  %d boxes checked, %d failures; control (boxes moved onto y = x) rejected %d/%d'
              % (nbox, bad, ctrl_rej, nbox))
        if ctrl_rej != nbox and first is None:
            first = '%s: control not rejected' % fn.split('/')[-1]
        allok &= ok and bad == 0 and ctrl_rej == nbox
    print('CERTIFIED' if allok else 'NOT CERTIFIED: first failure at %s' % first)
    return 0 if allok else 1


if __name__ == '__main__':
    sys.exit(main())
