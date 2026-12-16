#!/usr/bin/env python3
# Copyright (c) 2026 XTT. Released under Apache 2.0 license as described in the file LICENSE.
"""Certificate for (A1), and X̄_R ⊂ N_R on a certified x-range.

Usage: python3 -I a1_cert.py [centre_curve.txt] [L_r output]   (defaults beside this file)

Rigour.  Y is a cubic B-spline with dyadic knots and dyadic coefficients (centre_curve.py), so on each cell's
closed x-range the exact range [Y'_min, Y'_max] of Y' is computed in rationals (Y' is a quadratic per piece:
ends and vertex).  Tucker's cone C(r) (file endpoints a, b, decimal strings read outward by mpmath iv at 40
digits) is the slope interval [s(b), s(a)] (tucker_cone.cone_lorenz); its endpoints are turned into rationals
(the interval endpoints, exactly).  Checked, in rationals:
    s(b)^+ < Y'_min  and  Y'_max < s(a)^-          ((1, Y'(x)) in int C(r) for all x in the x-range of r)
m_r := min(Y'_min - s(b)^+, s(a)^- - Y'_max) > 0 is a lower bound of the slope margin; then for every x in the
x-range of r the sector {|dη| <= |dx| m_r} (η = y - Y(x)) lies in C(r), and L_r := 1/m_r (written rounded up,
so a vector outside int C(r) at a point of r satisfies |dx| < L_r |dη| strictly).
Angular margin: Tucker angle th(Y') = atan((K2 - Y')/(Y' - K3)) (decreasing), margin
min(th(Y'_max) - a, b - th(Y'_min)), interval lower bound, degrees.
X̄_R ⊂ N_R: [x_a', x_b'] cut into closed pieces I (dyadic); rational enclosure of Y on I (exact range where Y is
monotone on each spline piece met, centre_curve.value_range); the closed Lorenz box I x Y(I) meets a NONEMPTY list of grid cells, all of them in N_R
(tucker_cone.rects_meeting: separating-axis test, outward rounding, never misses a cell).  The grid cells tile the
plane, so the box lies in N_R.  The range grows from the middle until the first piece that fails at width 2^-14.
Controls that must fail: (i) Y' + 1/2 in place of Y'; (ii) the cone of the worst-margin cell narrowed to its
centre +- 0.01 deg; (iii) X̄ ⊂ N_R for Y + 1/2 on one piece at the middle.
"""
import os
import sys
import hashlib
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import nr_cells as nc                      # noqa: E402
import tucker_cone as tc                   # noqa: E402
from centre_curve import Curve             # noqa: E402
from mpmath import iv, mp                  # noqa: E402
from mpmath.libmp import from_rational, to_rational   # noqa: E402

iv.dps = 40


def require(ok, what):
    if not ok:
        print('NOT CERTIFIED:', what)
        sys.exit(1)


def fr2iv(F):
    F = Fr(F)
    return iv.make_mpf((from_rational(F.numerator, F.denominator, iv.prec, 'f'),
                        from_rational(F.numerator, F.denominator, iv.prec, 'c')))


def iv_lo(I):
    p, q = to_rational(I._mpi_[0])
    return Fr(int(p), int(q))


def iv_hi(I):
    p, q = to_rational(I._mpi_[1])
    return Fr(int(p), int(q))


def theta_deg(Yp):
    """Tucker angle of (1, Y') in degrees, interval; Yp an iv interval"""
    return iv.atan2(tc.K2 - Yp, Yp - tc.K3) * 180 / iv.pi


def cell_check(cur, c, rec, shift=Fr(0), cone=None):
    xl, xh = Fr(c[0] + c[1] - 2, 256), Fr(c[0] + c[1] + 2, 256)
    dlo, dhi = cur.deriv_range(xl, xh)
    dlo += shift; dhi += shift
    if cone is None:
        cl = tc.cone_lorenz(rec)
        a, b = iv.mpf(rec['a']), iv.mpf(rec['b'])
    else:                                   # (a_str, b_str) override, for the control
        rr = dict(rec); rr['a'], rr['b'] = cone
        cl = tc.cone_lorenz(rr)
        a, b = iv.mpf(cone[0]), iv.mpf(cone[1])
    sb_hi = iv_hi(cl['slope_lo'])           # upper end of s(b)
    sa_lo = iv_lo(cl['slope_hi'])           # lower end of s(a)
    require(dlo > iv_hi(tc.K3), 'Y\' <= K3 on a cell')
    ok = sb_hi < dlo and dhi < sa_lo
    m = min(dlo - sb_hi, sa_lo - dhi)
    th_max = theta_deg(fr2iv(dlo))          # th is decreasing in Y'
    th_min = theta_deg(fr2iv(dhi))
    mdeg = min(float((th_min - a).a), float((b - th_max).a))
    return ok, m, mdeg, (dlo, dhi)


def ceil_dec(F, digits=12):
    """decimal string >= F (positive Fraction), 'digits' significant"""
    from decimal import Decimal, getcontext, ROUND_CEILING
    getcontext().prec = digits
    getcontext().rounding = ROUND_CEILING
    v = Decimal(F.numerator) / Decimal(F.denominator)
    require(Fr(str(v)) >= F, 'decimal rounding up')
    return str(v)


def floor_dec(F, digits=12):
    from decimal import Decimal, getcontext, ROUND_FLOOR
    getcontext().prec = digits
    getcontext().rounding = ROUND_FLOOR
    v = Decimal(F.numerator) / Decimal(F.denominator)
    require(Fr(str(v)) <= F, 'decimal rounding down')
    return str(v)


def box_in_NR(recs, NR, xl, xh, ylo, yhi):
    X = iv.make_mpf((fr2iv(xl)._mpi_[0], fr2iv(xh)._mpi_[1]))
    Y = iv.make_mpf((fr2iv(ylo)._mpi_[0], fr2iv(yhi)._mpi_[1]))
    L, inN = tc.rects_meeting(recs, X, Y)
    return len(L) > 0 and inN and all(d['cell'] in NR for d in L)


def piece_in_NR(cur, recs, NR, xl, xh, shift=Fr(0), depth=0):
    r = cur.value_range(xl, xh)
    if box_in_NR(recs, NR, xl, xh, r[0] + shift, r[1] + shift):
        return True
    if depth < 4:                           # subdivide a little before declaring failure
        mid = (xl + xh) / 2
        return (piece_in_NR(cur, recs, NR, xl, mid, shift, depth + 1)
                and piece_in_NR(cur, recs, NR, mid, xh, shift, depth + 1))
    return False


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, 'centre_curve.txt')
    outL = sys.argv[2] if len(sys.argv) > 2 else os.path.join(HERE, 'L_r.txt')
    cur, sha = Curve.read(path)
    print('centre curve %s sha256 %s: x0 = %s, h = %s, %d pieces, domain [%s, %s]'
          % (os.path.basename(path), sha, cur.x0, cur.h, cur.n, cur.x0, cur.x1))
    recs, NR = nc.load_NR()
    xa = min(Fr(u + v - 2, 256) for (u, v) in NR); xb = max(Fr(u + v + 2, 256) for (u, v) in NR)
    require(cur.x0 <= xa and xb <= cur.x1, 'x-range of N_R not in the domain of Y')
    print('N_R: %d cells, x-range [%s, %s] = [%.6f, %.6f], inside the domain' % (len(NR), xa, xb, xa, xb))
    fails = 0

    # ---- (A1) for every cell
    rows = []
    bad = 0
    for c in sorted(NR):
        ok, m, mdeg, d = cell_check(cur, c, NR[c])
        bad += not ok
        rows.append((c, ok, m, mdeg, d))
    worst = min(rows, key=lambda r: r[2])
    worstd = min(rows, key=lambda r: r[3])
    # printed lower bounds are rounded down, upper bounds up
    print('(A1): %d of %d cells pass; worst slope margin m_r >= %s at cell %s (x-range [%.4f, %.4f]),'
          ' L_max <= %s' % (len(NR) - bad, len(NR), floor_dec(worst[2], 7) if worst[2] > 0 else worst[2], worst[0],
                            *nc.xrange_cell(worst[0]), ceil_dec(1 / worst[2], 8) if worst[2] > 0 else 'inf'))
    print('      worst Tucker-angle margin >= %s deg at cell %s (x-range [%.4f, %.4f], cone [%s, %s])'
          % (floor_dec(Fr(worstd[3]) - Fr(1, 10 ** 9), 5), worstd[0], *nc.xrange_cell(worstd[0]),
             NR[worstd[0]]['a'], NR[worstd[0]]['b']))
    fails += bad > 0
    with open(outL, 'w') as fh:
        fh.write('# L_r for every cell of N_R; centre curve sha256 %s\n' % sha)
        fh.write('# u v  m_r(lower bound, slope)  L_r = 1/m_r (upper bound)  Tucker-angle margin (deg, lower '
                 'bound, 6 digits)  x-range\n')
        for c, ok, m, mdeg, d in rows:
            fh.write('%d %d %s %s %.6f %.6f %.6f\n' % (c[0], c[1], floor_dec(m), ceil_dec(1 / m), mdeg - 5e-7,
                                                       *nc.xrange_cell(c)))
    print('      L_r written to %s (sha256 %s)' % (outL, hashlib.sha256(open(outL, 'rb').read()).hexdigest()))
    # margins by x (for the record)
    byx = {}
    for c, ok, m, mdeg, d in rows:
        k = int((nc.xrange_cell(c)[0] + nc.xrange_cell(c)[1]) / 2 // 1)
        byx[k] = min(byx.get(k, m), m)
    print('      worst m_r per unit x-bin (m_r rounded down, 1/m_r up): '
          + ', '.join('[%d,%d): %s (L %s)' % (k, k + 1, floor_dec(v, 3), ceil_dec(1 / v, 3))
                      for k, v in sorted(byx.items())))

    # ---- controls (must fail)
    badc = sum(not cell_check(cur, c, NR[c], shift=Fr(1, 2))[0] for c in NR)
    print('control (i) Y\' + 1/2: %d of %d cells fail (must be > 0)' % (badc, len(NR)))
    fails += badc == 0
    c = worstd[0]; r = NR[c]
    ctr = (Fr(r['a']) + Fr(r['b'])) / 2
    cone = (str(float(ctr - Fr(1, 100))), str(float(ctr + Fr(1, 100))))
    okc = cell_check(cur, c, r, cone=cone)[0]
    print('control (ii) cone of %s narrowed to %s: passes = %s (must be False)' % (c, cone, okc))
    fails += okc

    # ---- X̄_R ⊂ N_R
    step = Fr(1, 256)
    mid = Fr(int((xa + xb) / 2 * 256), 256)
    okm = piece_in_NR(cur, recs, NR, mid, mid + step)
    print('X̄_R: middle piece [%s, %s] in N_R: %s' % (mid, mid + step, okm))
    require(okm, 'middle piece not in N_R')
    okc = piece_in_NR(cur, recs, NR, mid, mid + step, shift=Fr(1, 2))
    print('control (iii) Y + 1/2 on the middle piece in N_R: %s (must be False)' % okc)
    fails += okc
    # grid-vertex sanity: a degenerate box at a vertex shared by four N_R cells meets all four
    c0 = next(c for c in sorted(NR) if all(((c[0] + du, c[1] + dv) in NR) for du in (0, 2) for dv in (0, 2)))
    vx1, vx2 = Fr(c0[0] + 1, 256), Fr(c0[1] + 1, 256)
    X = fr2iv(vx1) + fr2iv(vx2); Y = tc.K2 * fr2iv(vx1) + tc.K3 * fr2iv(vx2)
    Lv, inv = tc.rects_meeting(recs, X, Y)
    print('grid-vertex check: point box at the common vertex of %s and its 3 neighbours meets %d cells (must be >= 4)'
          % (c0, len(Lv)))
    fails += len(Lv) < 4
    ends = {}
    for sgn in (+1, -1):
        x = mid + step if sgn > 0 else mid
        st = step
        while st >= Fr(1, 2 ** 14):
            nx = x + sgn * st
            if nx > cur.x1 or nx < cur.x0:
                st /= 2; continue
            lo_, hi_ = (x, nx) if sgn > 0 else (nx, x)
            if piece_in_NR(cur, recs, NR, lo_, hi_):
                x = nx
            else:
                st /= 2
        ends[sgn] = x
    print('X̄_R ⊂ N_R certified on [x_a\', x_b\'] = [%s, %s] = [%.6f, %.6f] (each extension fails at 2^-14)'
          % (ends[-1], ends[1], ends[-1], ends[1]))
    print('controls and checks: %s' % ('all as expected' if fails == 0 else '%d UNEXPECTED' % fails))
    return 1 if fails else 0


if __name__ == '__main__':
    sys.exit(main())
