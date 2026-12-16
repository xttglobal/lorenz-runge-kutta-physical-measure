#!/usr/bin/env python3
# Copyright (c) 2026 XTT. Released under Apache 2.0 license as described in the file LICENSE.
"""(A2) bulk certificate: X̄_R outside the window |s - 2.9| <= 1e-4.

Usage: python3 -I a2_bulk.py <engine main|alt> <nproc> <out-prefix> [s_lo s_hi] [w0 w1]
  s-domain default [x_a', x_b'] = [-87269/16384, 127673/16384]; window default [28999/10000, 29001/10000].

For each closed dyadic piece I of the s-domain outside the window (adaptive bisection on failure):
 1. B = I x Y(I) (exact rational enclosure, centre_curve.value_range, rounded outward to doubles) contains X̄_R over I.
 2. CAPD C0 map (a2_c0map, IPoincareMap, z = 27, downward) gives a box P(B) ⊂ [a, b] x [c, d].  If d - c... the
    side: y - x < 0 on the box => N_R side; y - x > 0 => S-reduce (S = -id); straddling => fail.
 3. η over the reduced box: η ∈ [c - max Y[a,b], d - min Y[a,b]], E := max|η|.  For any w in the box, with any L' <= L,
    Bx(w) enlarged by δ lies in the region
        Reg(L) = {(x, Y(x) + η): x ∈ [a - L E - δ, b + L E + δ], η ∈ [min(0, η_lo) - δ, max(0, η_hi) + δ]}.
    Reg(L) is covered by the aligned columns [k, k+1] 2^-10 meeting its x-range, each with η rounded outward to the
    grid 2^-12, as Lorenz boxes [x0, x1] x [Y_min + η_min, Y_max + η_max]; each meets a NONEMPTY list of grid cells,
    all in N_R (separating-axis test of tucker_cone, outward rounding).
    L starts as max L_r over cells met by the image box; iterated until max L_r over the cells met by Reg(L) <= L.
    Then every cell met by Bx(w) (any L' <= L) has L_r <= L, and Bx(w) + δ ⊂ Reg(L) ⊂ N_R.
 4. x-range of Reg(L) ⊂ [x_a' + m, x_b' - m].
 PASS of a piece = 1-4.  Constants δ = m = 2^-16.  All comparisons in exact rationals.
Control (must fail): the test of 3-4 repeated on every certified image box with 10 L (no further splitting).
"""
import os, sys, time, gzip, subprocess, hashlib
from fractions import Fraction as Fr
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
H0 = os.path.dirname(HERE)
sys.path.insert(0, H0); sys.path.insert(0, os.path.join(H0, '..', 'd_statement'))
import nr_cells as nc                      # noqa: E402
import tucker_cone as tc                   # noqa: E402
from centre_curve import Curve             # noqa: E402
from mpmath import iv, mp                  # noqa: E402
from a1_cert import fr2iv                  # noqa: E402

iv.dps = 40
XA, XB = Fr(-87269, 16384), Fr(127673, 16384)
DELTA = M = Fr(1, 2 ** 16)
CW = Fr(1, 1024)
MAXDEPTH = 40

G = {}


def down(F):          # largest double <= F
    f = float(F)
    while Fr(f) > F:
        f = float.__new__(float, f); import math; f = math.nextafter(f, -math.inf)
    return f


def up(F):
    import math
    f = float(F)
    while Fr(f) < F:
        f = math.nextafter(f, math.inf)
    return f


def init(engine):
    G['cur'], G['sha'] = Curve.read(os.path.join(H0, 'centre_curve.txt'))
    G['recs'], G['NR'] = nc.load_NR()
    Lr = {}
    for line in open(os.path.join(H0, 'L_r.txt')):
        if line.startswith('#'):
            continue
        f = line.split()
        Lr[(int(f[0]), int(f[1]))] = Fr(f[3])
    G['Lr'] = Lr
    G['proc'] = subprocess.Popen([os.path.join(HERE, 'build', engine, 'a2_c0map'), engine], stdin=subprocess.PIPE,
                                 stdout=subprocess.PIPE, text=True, bufsize=1)


def capd(xl, xh, yl, yh):
    p = G['proc']
    p.stdin.write('0 %s %s %s %s\n' % (xl.hex(), xh.hex(), yl.hex(), yh.hex())); p.stdin.flush()
    f = p.stdout.readline().split()
    if f[1] != 'OK':
        return None, ' '.join(f[2:])
    return [Fr(float.fromhex(t)) for t in f[2:6]], ''


def cells_of(X0, X1, Y0, Y1):
    """None if the closed Lorenz box meets a grid cell outside N_R (or meets no cell); else max L_r over the cells
    met.  Same candidate enumeration and separating-axis test as tucker_cone.rects_meeting (outward rounding, never
    misses a cell), without the cone evaluation."""
    X = iv.make_mpf((fr2iv(X0)._mpi_[0], fr2iv(X1)._mpi_[1]))
    Y = iv.make_mpf((fr2iv(Y0)._mpi_[0], fr2iv(Y1)._mpi_[1]))
    bx1, bx2 = tc.lorenz_to_tucker(X, Y)
    ulo = int(mp.floor(bx1.a * 256)) - 2; uhi = int(mp.ceil(bx1.b * 256)) + 2
    vlo = int(mp.floor(bx2.a * 256)) - 2; vhi = int(mp.ceil(bx2.b * 256)) + 2
    NR, Lr, Lm, n = G['NR'], G['Lr'], None, 0
    for cu in range(ulo | 1, uhi + 1, 2):
        for cv in range(vlo | 1, vhi + 1, 2):
            if not tc.cell_meets_box(cu, cv, X, Y):
                continue
            if (cu, cv) not in NR:
                return None
            n += 1
            Lm = Lr[(cu, cv)] if Lm is None else max(Lm, Lr[(cu, cv)])
    return Lm if n else None


EQ = Fr(1, 2 ** 12)       # η quantum: column tests use [floor(el), ceil(eh)] on this grid (a superset, cached)


def column_L(k, qe0, qe1):
    key = (k, qe0, qe1)
    C = G.setdefault('cache', {})
    if key not in C:
        x0, x1 = k * CW, (k + 1) * CW
        ylo, yhi = G['cur'].value_range(x0, x1)
        C[key] = cells_of(x0, x1, ylo + qe0 * EQ, yhi + qe1 * EQ)
    return C[key]


def region_L(xl, xh, el, eh):
    """max L_r over the cells met by a superset of Reg = {(x, Y(x)+η): x∈[xl,xh], η∈[el,eh]} (whole aligned columns
    of width CW, η rounded outward to the grid EQ); None if that superset is not in N_R"""
    cur = G['cur']
    k0, k1 = int(xl // CW), int(-((-xh) // CW)) - 1
    if k0 * CW < cur.x0 or (k1 + 1) * CW > cur.x1:
        return None
    qe0, qe1 = int(el // EQ), int(-((-eh) // EQ))
    Lm = Fr(0)
    for k in range(k0, k1 + 1):
        r = column_L(k, qe0, qe1)
        if r is None:
            return None
        Lm = max(Lm, r)
    return Lm


def box_test(img, Lmult=1):
    """img = [a, b, c, d] reduced to N_R side. Returns (ok, L, reason, E, xmargin)"""
    a, b, c, d = img
    cur = G['cur']
    if a < cur.x0 or b > cur.x1:
        return False, None, 'x outside spline domain', None, None
    ylo, yhi = cur.value_range(a, b)
    el, eh = c - yhi, d - ylo
    E = max(abs(el), abs(eh))
    e0, e1 = min(Fr(0), el) - DELTA, max(Fr(0), eh) + DELTA
    if E > Fr(1, 64):                                                   # speed only: failing is conservative
        return False, None, '|eta| > 1/64', E, None
    L = cells_of(a, b, c, d)
    if L is None:
        return False, None, 'image box not in N_R', E, None
    L = L * Lmult
    for _ in range(30):
        hw = L * E + DELTA
        xl, xh = a - hw, b + hw
        if xl < XA + M or xh > XB - M:
            return False, L, 'x-range beyond [x_a\'+m, x_b\'-m]', E, min(xl - XA, XB - xh)
        Ln = region_L(xl, xh, e0, e1)
        if Ln is None:
            return False, L, 'region leaves N_R', E, None
        Ln = Ln * Lmult
        if Ln <= L:
            return True, L, 'ok', E, min(xl - XA, XB - xh)
        L = Ln
    return False, L, 'L iteration', E, None


def piece(args):
    s0, s1, depth = args
    cur = G['cur']
    ylo, yhi = cur.value_range(s0, s1)
    img, why = capd(down(s0), up(s1), down(ylo), up(yhi))
    if img is None:
        return (s0, s1, depth, False, 'capd: ' + why, None, None, None, None, None)
    a, b, c, d = img
    dlo, dhi = c - b, d - a          # y - x over the box
    if dhi < 0:
        side, red = 'R', img
    elif dlo > 0:
        side, red = 'L', [-b, -a, -d, -c]
    else:
        return (s0, s1, depth, False, 'image straddles y = x', img, None, None, None, None)
    if red[1] - red[0] > Fr(1, 32) or red[3] - red[2] > Fr(1, 32):     # speed only: failing is conservative
        return (s0, s1, depth, False, 'image box wider than 1/32', img, side, None, None, None)
    ok, L, why, E, xm = box_test(red)
    ctrl = None
    if ok:
        ctrl = box_test(red, Lmult=10)[0]
    return (s0, s1, depth, ok, why, img, side, L, E, (xm, ctrl))


def main():
    engine, nproc, pref = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    s_lo, s_hi = (Fr(sys.argv[4]), Fr(sys.argv[5])) if len(sys.argv) > 5 else (XA, XB)
    w0, w1 = (Fr(sys.argv[6]), Fr(sys.argv[7])) if len(sys.argv) > 7 else (Fr(28999, 10000), Fr(29001, 10000))
    t0 = time.time()
    shas = {p: hashlib.sha256(open(p, 'rb').read()).hexdigest()[:16] for p in
            [os.path.join(H0, 'centre_curve.txt'), os.path.join(H0, 'L_r.txt'), os.path.abspath(__file__),
             os.path.join(HERE, 'a2_c0map.cpp')]}
    print('engine %s  nproc %d  s-domain [%s, %s]  window (%s, %s)  delta = m = %s  column %s' %
          (engine, nproc, s_lo, s_hi, w0, w1, DELTA, CW))
    for p, h in shas.items():
        print('  sha256[:16] %s %s' % (h, os.path.basename(p)))
    # initial pieces: 2^-10 grid, cut at the window ends
    cuts = sorted(set([s_lo, s_hi] + [w for w in (w0, w1) if s_lo < w < s_hi] + [Fr(k, 1024) for k in range(int(s_lo * 1024) + 1, int(s_hi * 1024) + 1)
                                                    if s_lo < Fr(k, 1024) < s_hi]))
    todo = [(p, q, 0) for p, q in zip(cuts[:-1], cuts[1:]) if not (p >= w0 and q <= w1)]
    passed, failed = [], []
    out = gzip.open(pref + '_pieces.txt.gz', 'wt')
    out.write('# s0 s1 depth ok reason img(a b c d) side L E xmargin ctrl10L_passes\n')
    with Pool(nproc, initializer=init, initargs=(engine,)) as pool:
        rnd = 0
        while todo:
            nxt = []
            for r in pool.imap_unordered(piece, todo, chunksize=4):
                s0, s1, depth, ok, why = r[:5]
                out.write('%s %s %d %d %s %s %s %s %s %s\n' % (s0, s1, depth, ok, why.replace(' ', '_'),
                          None if r[5] is None else ' '.join(float(v).hex() for v in r[5]), r[6],
                          None if r[7] is None else float(r[7]), None if r[8] is None else float(r[8]),
                          None if r[9] is None else '%s %s' % (None if r[9][0] is None else float(r[9][0]), r[9][1])))
                if ok:
                    passed.append(r)
                elif depth < MAXDEPTH:
                    m = (s0 + s1) / 2
                    nxt += [(s0, m, depth + 1), (m, s1, depth + 1)]
                else:
                    failed.append(r)
            print('round %d: %d pieces, %d passed so far, %d to split, %d given up (%.0fs)' %
                  (rnd, len(todo), len(passed), len(nxt), len(failed), time.time() - t0), flush=True)
            todo = nxt; rnd += 1; out.flush()
    out.close()
    # coverage check: passed pieces tile the s-domain minus the window
    iv_ = sorted((r[0], r[1]) for r in passed)
    covered = []
    for p, q in iv_:
        if covered and covered[-1][1] == p:
            covered[-1][1] = q
        else:
            covered.append([p, q])
    print('passed pieces: %d; covered s-intervals: %s' % (len(passed), [(float(p), float(q)) for p, q in covered]))
    Lmax = max(r[7] for r in passed) if passed else None
    xmin = min(r[9][0] for r in passed) if passed else None
    nctrl = sum(1 for r in passed if r[9][1] is False)
    print('max L used %s; min x-margin to [x_a\', x_b\'] %s (m = %s)' % (float(Lmax) if Lmax else None,
                                                                    float(xmin) if xmin else None, float(M)))
    print('control 10L: %d of %d certified image boxes FAIL with 10 L (must be > 0)' % (nctrl, len(passed)))
    want = [[s_lo, w0], [w1, s_hi]] if s_lo < w0 and w1 < s_hi else [[s_lo, s_hi]]
    full = covered == want and not failed
    print('given up: %d pieces' % len(failed))
    for r in failed[:20]:
        print('  [%s, %s] %s' % (float(r[0]), float(r[1]), r[4]))
    print('total %.0fs' % (time.time() - t0))
    print('CERTIFIED' if full and nctrl > 0 else ('NOT CERTIFIED: %s' % ('control did not fail' if full else
                                                                         'coverage incomplete')))
    return 0 if full and nctrl > 0 else 1


if __name__ == '__main__':
    sys.exit(main())
