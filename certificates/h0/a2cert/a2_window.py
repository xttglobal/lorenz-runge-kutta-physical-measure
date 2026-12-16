#!/usr/bin/env python3
# Copyright (c) 2026 XTT. Released under Apache 2.0 license as described in the file LICENSE.
"""(A2) window certificate: the S-reduced images R(X̄(W ∖ Γ)) and t⁻.

Usage: python3 -I a2_window.py <engine main|alt> [nsplit]
The statement decided and the control are stated in the accompanying paper.  Box test of a2_bulk.py (items 3-4) with the
leaf bound L_pb (one-step pull-back, certified from CAPD C1 maps of the cells) in place of L_r, η given directly.

L_pb on a cell r (Lorenz bounding box r̂ ⊃ r, split nsplit x nsplit): for each piece Q, CAPD gives [P](Q), [DP](Q).
For a vector v = (t, Y'(x) t + 1) (dη = 1, dx = t) and a cell r' of N met by [P](Q) with cone slopes [s_lo, s_hi]
(dy/dx, Lorenz): DP v ∈ int C(r') iff q(t) := (r1·v)(r2·v) < 0, r1 = row2 - s_lo row1, r2 = row2 - s_hi row1.
r_i·v = α_i t + β_i, α_i = r_i·(1, Y'), β_i = r_i·(0, 1).  If α1 α2 < 0 (DP (1, Y') ∈ int C(r'), certified), then
{q ≥ 0} = [min t_i, max t_i] with t_i = -β_i/α_i, so every v with DP v ∉ int C(r') has |dx| ≤ max|t_i| |dη|, and the
direction dη = 0 is excluded.  L_pb(r) = (1 + 2^-20) max over pieces, r', i of the interval upper bound of |t_i|.
Any failure (CAPD, no N-cell met, α1 α2 < 0 not certified) gives L_pb = 10^9 (the box test then fails).
"""
import os, sys, time, re
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import a2_bulk as B                         # noqa: E402  (also puts h0 and d_statement on sys.path)
import subprocess                           # noqa: E402
from mpmath import iv, mp                   # noqa: E402
tc, G, fr2iv = B.tc, B.G, B.fr2iv
from a1_cert import iv_lo                   # noqa: E402

DELTA, M, CW, EQ, XA, XB = B.DELTA, B.M, B.CW, B.EQ, B.XA, B.XB
W0, W1 = Fr(28999, 10000), Fr(29001, 10000)
BIG = Fr(10 ** 9)
CAPD_MAIN_LOG = os.path.join(HERE, '..', '..', 'itinerary', 'logs', 'capd_main.log')
# t^- enclosure source: capd_main.log by default; A2_TMINUS_LOG=<path> (e.g. capd_alt.log) for an independent enclosure
TMINUS_LOG = os.environ.get('A2_TMINUS_LOG', CAPD_MAIN_LOG)


def iv_hi(I):
    return -iv_lo(-I)


def ivfr(lo, hi):
    return iv.make_mpf((fr2iv(lo)._mpi_[0], fr2iv(hi)._mpi_[1]))


def hexiv(a, b):
    return iv.mpf([float.fromhex(a), float.fromhex(b)])


# ---------------------------------------------------------------- the C1 worker and L_pb

def c1(xl, xh, yl, yh):
    p = G['c1']
    p.stdin.write('0 %s %s %s %s\n' % (xl.hex(), xh.hex(), yl.hex(), yh.hex())); p.stdin.flush()
    f = p.stdout.readline().split()
    if f[1] != 'OK':
        return None
    v = f[2:]
    return [hexiv(v[2 * i], v[2 * i + 1]) for i in range(6)]       # Px, Py, a, b, c, d


CONE = {}


def cone_of(rec):
    k = (rec['u'], rec['v'])
    if k not in CONE:
        c = tc.cone_lorenz(rec)
        CONE[k] = (c['slope_lo'], c['slope_hi'])
    return CONE[k]


def lpb_piece(xl, xh, yl, yh):
    r = c1(xl, xh, yl, yh)
    if r is None:
        return None, 'capd'
    Px, Py, a, b, c, d = r
    lst, _ = tc.rects_meeting(G['recs'], Px, Py)       # cells of N met (N_R or S-images in N_L; same cone)
    if not lst:
        return None, 'image meets no cell of N'
    dlo, dhi = G['cur'].deriv_range(Fr(xl), Fr(xh))
    Yp = ivfr(dlo, dhi)
    best = Fr(0)
    for e in lst:
        slo, shi = cone_of(e['rec'])
        out = []
        for s in (slo, shi):
            r1x, r1y = c - s * a, d - s * b                   # row2 - s row1
            al = r1x + r1y * Yp
            be = r1y
            out.append((al, be))
        (a1, b1), (a2, b2) = out
        if not ((a1 > 0 and a2 < 0) or (a1 < 0 and a2 > 0)):
            return None, 'DP(1,Y\') in int C(r\') not certified'
        for al, be in out:
            t = abs(be / al)
            best = max(best, iv_hi(t))
    return best, 'ok'


def lpb_cell(cell):
    if cell in G['lpb']:
        return G['lpb'][cell]
    cu, cv = cell
    s = iv.mpf(2) ** -8
    x1 = iv.mpf([cu - 1, cu + 1]) * s
    x2 = iv.mpf([cv - 1, cv + 1]) * s
    X, Y = x1 + x2, tc.K2 * x1 + tc.K3 * x2
    xl, xh, yl, yh = B.down(iv_lo(X)), B.up(iv_hi(X)), B.down(iv_lo(Y)), B.up(iv_hi(Y))
    res, why = None, ''
    for n in (G['nsplit'], 2 * G['nsplit'], 4 * G['nsplit']):
        xs = [xl] + [B.up(Fr(xl) + (Fr(xh) - Fr(xl)) * i / n) for i in range(1, n)] + [xh]
        ys = [yl] + [B.up(Fr(yl) + (Fr(yh) - Fr(yl)) * i / n) for i in range(1, n)] + [yh]
        res = Fr(0)
        for i in range(n):
            for j in range(n):
                v, why = lpb_piece(xs[i], xs[i + 1], ys[j], ys[j + 1])
                if v is None:
                    res = None; break
                res = max(res, v)
            if res is None:
                break
        if res is not None:
            break
    L = BIG if res is None else res * (1 + Fr(1, 2 ** 20))
    G['lpb'][cell] = L
    G['lpb_why'][cell] = (why if res is None else 'ok', n)
    return L


class LazyLpb(dict):
    def __missing__(self, cell):
        return lpb_cell(cell)


# ---------------------------------------------------------------- boxes

def eta_range(a, b, c, d):
    ylo, yhi = G['cur'].value_range(a, b)
    return c - yhi, d - ylo


def box_test_eta(a, b, el, eh, Lmult=1):
    """a2_bulk.box_test (its items 3-4) with η ∈ [el, eh] given directly and no E > 1/64 cut."""
    cur = G['cur']
    if a < cur.x0 or b > cur.x1:
        return False, None, 'x outside spline domain', None, None
    E = max(abs(el), abs(eh))
    e0, e1 = min(Fr(0), el) - DELTA, max(Fr(0), eh) + DELTA
    L = B.region_L(a, b, el, eh)
    if L is None:
        return False, None, 'box not in N_R', E, None
    L = L * Lmult
    for _ in range(30):
        hw = L * E + DELTA
        xl, xh = a - hw, b + hw
        if xl < XA + M or xh > XB - M:
            return False, L, 'x-range beyond [x_a\'+m, x_b\'-m]', E, min(xl - XA, XB - xh)
        Ln = B.region_L(xl, xh, e0, e1)
        if Ln is None:
            return False, L, 'region leaves N_R', E, None
        Ln = Ln * Lmult
        if Ln <= L:
            return True, L, 'ok', E, min(xl - XA, XB - xh)
        L = Ln
    return False, L, 'L iteration', E, None


def cells_list(X0, X1, Y0, Y1):
    """cells met by the closed Lorenz box (a2_bulk.cells_of enumeration); None if one is outside N_R or none met"""
    X, Y = ivfr(X0, X1), ivfr(Y0, Y1)
    bx1, bx2 = tc.lorenz_to_tucker(X, Y)
    ulo = int(mp.floor(bx1.a * 256)) - 2; uhi = int(mp.ceil(bx1.b * 256)) + 2
    vlo = int(mp.floor(bx2.a * 256)) - 2; vhi = int(mp.ceil(bx2.b * 256)) + 2
    out = []
    for cu in range(ulo | 1, uhi + 1, 2):
        for cv in range(vlo | 1, vhi + 1, 2):
            if not tc.cell_meets_box(cu, cv, X, Y):
                continue
            if (cu, cv) not in G['NR']:
                return None
            out.append((cu, cv))
    return out or None


def slope_hull(cells, x0, x1):
    """[σ_lo, σ_hi] ⊃ {dy/dx - Y'(x) : cone slopes of the cells, x ∈ [x0, x1]} (Fractions)"""
    dlo, dhi = G['cur'].deriv_range(x0, x1)
    lo = hi = None
    for c in cells:
        slo, shi = cone_of(G['NR'][c])
        l, h = iv_lo(slo) - dhi, iv_hi(shi) - dlo
        lo = l if lo is None else min(lo, l)
        hi = h if hi is None else max(hi, h)
    return lo, hi


def imul(s, d):
    p = [s[0] * d[0], s[0] * d[1], s[1] * d[0], s[1] * d[1]]
    return min(p), max(p)


def wedge(Abox, Tbox):
    """Abox, Tbox = (x0, x1, e0, e1). Returns (sigma, columns [(k, lo, hi)]) or (None, reason)."""
    xlo, xhi = min(Abox[0], Tbox[0]), max(Abox[1], Tbox[1])
    k0, k1 = int(xlo // CW), int(-((-xhi) // CW)) - 1
    sig = None
    for bx in (Abox, Tbox):
        ylo, yhi = G['cur'].value_range(bx[0], bx[1])
        cl = cells_list(bx[0], bx[1], ylo + bx[2], yhi + bx[3])
        if cl is None:
            return None, 'end box not in N_R'
        s = slope_hull(cl, bx[0], bx[1])
        sig = s if sig is None else (min(sig[0], s[0]), max(sig[1], s[1]))
    for it in range(40):
        cols, new = [], sig
        for k in range(k0, k1 + 1):
            x0, x1 = k * CW, (k + 1) * CW
            r = []
            for bx in (Abox, Tbox):
                lo, hi = imul(sig, (x0 - bx[1], x1 - bx[0]))
                r.append((bx[2] + lo, bx[3] + hi))
            lo, hi = max(r[0][0], r[1][0]), min(r[0][1], r[1][1])
            if lo > hi:
                return None, 'empty wedge column k=%d' % k
            qe0, qe1 = int(lo // EQ), int(-((-hi) // EQ))
            ylo, yhi = G['cur'].value_range(x0, x1)
            cl = cells_list(x0, x1, ylo + qe0 * EQ, yhi + qe1 * EQ)
            if cl is None:
                return None, 'wedge column k=%d leaves N_R' % k
            s = slope_hull(cl, x0, x1)
            new = (min(new[0], s[0]), max(new[1], s[1]))
            cols.append((k, lo, hi))
        if new == sig:
            return sig, cols
        sig = new
    return None, 'sigma iteration'


def tminus_box():
    for line in open(TMINUS_LOG):
        if line.startswith('hit 1 '):
            m = re.search(r'x=\[([^,]+), ([^\]]+)\] y=\[([^,]+), ([^\]]+)\]', line)
            w = Fr(1, 10 ** 13)
            return [Fr(m.group(1)) - w, Fr(m.group(2)) + w, Fr(m.group(3)) - w, Fr(m.group(4)) + w], line.strip()
    raise SystemExit('hit 1 not found')


def main():
    engine = sys.argv[1]
    G['nsplit'] = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    t0 = time.time()
    B.init(engine)
    G['c1'] = subprocess.Popen([os.path.join(HERE, 'build', engine, 'a2_c1map'), engine], stdin=subprocess.PIPE,
                               stdout=subprocess.PIPE, text=True, bufsize=1)
    G['lpb'], G['lpb_why'] = {}, {}
    Lr = G['Lr']
    print('engine %s  window (%s, %s)  delta = m = %s  column %s  nsplit %d' % (engine, W0, W1, DELTA, CW, G['nsplit']))
    # t^-
    T, tl = tminus_box()
    print('t^- box from %s (widened 1e-13): %s' % (os.path.basename(TMINUS_LOG), tl[:200]))
    Tx = (T[0], T[1]) + eta_range(*T)
    print('  T: x [%.15f, %.15f]  eta [%.3e, %.3e]' % (float(Tx[0]), float(Tx[1]), float(Tx[2]), float(Tx[3])))
    ok_all = True
    # end boxes A_j
    ends = []
    for w in (W0, W1):
        ylo, yhi = G['cur'].value_range(w, w)
        img, why = B.capd(B.down(w), B.up(w), B.down(ylo), B.up(yhi))
        if img is None:
            print('A at s = %s: CAPD FAIL %s' % (w, why)); ok_all = False; continue
        a, b, c, d = img
        if d - a < 0:
            red, side = img, 'R'
        elif c - b > 0:
            red, side = [-b, -a, -d, -c], 'L (S-reduced)'
        else:
            print('A at s = %s straddles y = x' % w); ok_all = False; continue
        Ab = (red[0], red[1]) + eta_range(*red)
        print('A at s = %s: image side %s; reduced x [%.12f, %.12f] eta [%.6e, %.6e]' %
              (w, side, float(Ab[0]), float(Ab[1]), float(Ab[2]), float(Ab[3])))
        ends.append((w, Ab))
    if not ok_all:
        print('NOT CERTIFIED: end boxes'); return 1
    # the wedge with L_pb
    G['Lr'] = LazyLpb(); G['cache'] = {}
    cols_all = []
    for w, Ab in ends:
        sig, cols = wedge(Ab, Tx)
        if sig is None:
            print('side s = %s: wedge FAIL %s' % (w, cols)); ok_all = False; continue
        emax = max(max(abs(lo), abs(hi)) for _, lo, hi in cols)
        print('side s = %s: sigma = dη/dx in [%.6f, %.6f]; %d columns k = %d..%d; max |η| in wedge %.4e (%.0fs)' %
              (w, float(sig[0]), float(sig[1]), len(cols), cols[0][0], cols[-1][0], float(emax), time.time() - t0),
              flush=True)
        cols_all += [(w, k, lo, hi) for k, lo, hi in cols]
    if not ok_all:
        print('NOT CERTIFIED: wedge'); return 1
    # box tests, L = L_pb
    res = []
    nfail = 0
    for i, (w, k, lo, hi) in enumerate(cols_all):
        if i % 400 == 0:
            print('  box tests: %d of %d columns, %d cells with L_pb, %d failed so far (%.0fs)' %
                  (i, len(cols_all), len(G['lpb']), nfail, time.time() - t0), flush=True)
        r = box_test_eta(k * CW, (k + 1) * CW, lo, hi)
        res.append((w, k, lo, hi, r))
        if not r[0]:
            nfail += 1
            if nfail <= 20:
                print('  FAIL column s=%s k=%d x [%.6f, %.6f] η [%.4e, %.4e]: %s L %s E %s' %
                      (w, k, float(k * CW), float((k + 1) * CW), float(lo), float(hi), r[2],
                       None if r[1] is None else float(r[1]), None if r[3] is None else float(r[3])))
    rT = box_test_eta(*Tx)
    print('t^- box: %s L %s E %.3e xmargin %s' % (rT[2], None if rT[1] is None else float(rT[1]), float(rT[3]),
                                                  None if rT[4] is None else float(rT[4])))
    Lmax = max([r[4][1] for r in res if r[4][0]] + [Fr(0)])
    xmin = min([r[4][4] for r in res if r[4][0]] or [None])
    nbig = sum(1 for v in G['lpb'].values() if v == BIG)
    print('L_pb computed on %d cells: max %s, min %s; %d cells failed (L_pb = 1e9): %s' %
          (len(G['lpb']), float(max(v for v in G['lpb'].values())), float(min(G['lpb'].values())), nbig,
           sorted((c, G['lpb_why'][c]) for c in G['lpb'] if G['lpb'][c] == BIG)[:10]))
    Lfin = [v for v in G['lpb'].values() if v < BIG]
    if Lfin:
        print('L_pb over the cells with finite bound: max %.6f' % float(max(Lfin)))
    print('columns: %d tested, %d failed; max L used %s; min x-margin %s (m = %s)' %
          (len(res), nfail, float(Lmax), None if xmin is None else float(xmin), float(M)), flush=True)
    passed = nfail == 0 and rT[0]
    # control: 10 L_pb on the same columns, in order; it stops at the first column that fails (a named place)
    nctrl, nctrlT, ntried = 0, 0, 0
    if passed:
        for w, k, lo, hi, r in res:
            ntried += 1
            rc = box_test_eta(k * CW, (k + 1) * CW, lo, hi, Lmult=10)
            if not rc[0]:
                nctrl = 1
                print('control 10 L_pb FAILS (as it must) at column s=%s k=%d x [%.6f, %.6f] η [%.4e, %.4e]: %s, '
                      '10 L = %s, E %s; L_pb certified there %s' %
                      (w, k, float(k * CW), float((k + 1) * CW), float(lo), float(hi), rc[2],
                       None if rc[1] is None else float(rc[1]), None if rc[3] is None else float(rc[3]), float(r[1])))
                break
        if not nctrl:
            nctrlT = 0 if box_test_eta(*Tx, Lmult=10)[0] else 1
    print('control 10 L_pb: %d failing column found after %d tried (t^- box: %s) (must be > 0)' %
          (nctrl, ntried, 'FAIL' if nctrlT else 'pass or not tried'), flush=True)
    ctrl_ok = nctrl + nctrlT > 0
    if passed and not ctrl_ok:
        G['Lr'] = Lr; G['cache'] = {}
        nlr = 0
        for w, k, lo, hi, r in res:
            if not box_test_eta(k * CW, (k + 1) * CW, lo, hi)[0]:
                nlr = 1
                print('control fallback, crude L_r in place of L_pb: FAILS at column s=%s k=%d' % (w, k))
                break
        print('control fallback (crude L_r): %d failing column found (must be > 0)' % nlr)
        ctrl_ok = nlr > 0
    print('total %.0fs' % (time.time() - t0))
    print('CERTIFIED' if passed and ctrl_ok else ('NOT CERTIFIED: %s' % ('control did not fail' if passed else
                                                                         'box tests failed')))
    return 0 if passed and ctrl_ok else 1


if __name__ == '__main__':
    sys.exit(main())
