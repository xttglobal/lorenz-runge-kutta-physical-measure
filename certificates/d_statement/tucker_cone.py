#!/usr/bin/env python3
# Copyright (c) 2026 XTT. Released under Apache 2.0 license as described in the file LICENSE.
"""Tucker's per-rectangle cone field (2002 Lorenz proof data), as interval data in Lorenz (x, y) on z = 27.

A module, imported by the (D) and (A1), (A2) programs; load() reads ../tucker_data/ResultFile by default.

What the data mean (read off the program sources that accompany Tucker's paper):
  ResultFile line:  u v P  c_stat h_stat  a b  pre_exp min_exp  u_lo v_lo 0  u_hi v_hi 0
  - cell(u, v) = 2^-P [u-1, u+1] x [v-1, v+1] in Tucker's (x1, x2) on x3 = 27, P = 8 on every line;
    N = union of the cells and their images under (x1, x2) -> -(x1, x2) (= S); the same line serves both.
  - cone C(r) = { t (cos th, sin th) : t real, th in [a, b] degrees }, tangent vectors (dx1, dx2) in Tucker's
    coordinates; closed, symmetric under v -> -v; the same cone at the cell and at its S-image.
  Tucker -> Lorenz: x = x1 + x2, y = K2 x1 + K3 x2 (tangent vectors transform the same way),
    T = sqrt(1201), K2 = (9 + T)/20, K3 = (9 - T)/20.

Rigour: mpmath interval arithmetic (outward rounding), decimal strings of the file parsed as intervals.
Every check on the file that fails ends the program with "NOT CERTIFIED: ..." (require below).
"""
import hashlib
import os

from mpmath import iv, mp

iv.dps = 40
mp.dps = 40

HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT = os.path.join(HERE, '..', 'tucker_data', 'ResultFile')
SHA = '1761265eb566d74cf1118af426538d57c5389011ca73b635f956d13ceea50046'

T = iv.sqrt(iv.mpf(1201))
K2 = (9 + T) / 20
K3 = (9 - T) / 20
DK = K2 - K3            # = T/10 > 0
DEG = iv.pi / 180


def require(ok, what):
    if not ok:
        raise SystemExit('NOT CERTIFIED: ' + what)


def load(path=DEFAULT):
    raw = open(path, 'rb').read()
    h = hashlib.sha256(raw).hexdigest()
    if h != SHA:
        raise SystemExit('ResultFile sha256 %s != %s' % (h, SHA))
    recs = {}
    for line in raw.decode().splitlines():
        f = line.split()
        if not f:
            continue
        require(len(f) == 15, 'ResultFile line format: ' + line[:40])
        u, v, P = int(f[0]), int(f[1]), int(f[2])
        require(P == 8 and u % 2 and v % 2, 'ResultFile cell format: ' + line[:40])
        require((f[3], f[4]) == ('2', '1'), 'ResultFile status columns: ' + line[:40])   # c_stat DONE, h_stat HIT
        require(f[11] == '0' and f[14] == '0', 'ResultFile columns 12, 15: ' + line[:40])   # never set
        recs[(u, v)] = dict(u=u, v=v, a=f[5], b=f[6], pre_exp=f[7], min_exp=f[8],
                            img_lo=(int(f[9]), int(f[10])), img_hi=(int(f[12]), int(f[13])))
    require(not any((-u, -v) in recs for (u, v) in recs), 'a cell and its S-image both listed')
    return recs


# ---------------------------------------------------------------- coordinates

def tucker_to_lorenz(d1, d2):
    return d1 + d2, K2 * d1 + K3 * d2


def lorenz_to_tucker(wx, wy):
    """each of x, y used once per component, so the interval range is tight up to rounding"""
    return (wy - K3 * wx) / DK, (K2 * wx - wy) / DK


# ---------------------------------------------------------------- cells meeting a box

def _overlap(I, J):
    return not (I.b < J.a or J.b < I.a)


def cell_meets_box(cu, cv, X, Y):
    """True unless the closed cell (actual location (cu, cv)) and the closed Lorenz box X x Y are certainly
    disjoint.  Separating-axis test on the four edge normals (Lorenz x, Lorenz y, Tucker x1, Tucker x2); each
    projection is a single-use expression, so this is exact up to outward rounding (never misses a meeting)."""
    s = iv.mpf(2) ** -8
    x1 = iv.mpf([cu - 1, cu + 1]) * s
    x2 = iv.mpf([cv - 1, cv + 1]) * s
    cx, cy = x1 + x2, K2 * x1 + K3 * x2
    bx1, bx2 = lorenz_to_tucker(X, Y)
    return _overlap(cx, X) and _overlap(cy, Y) and _overlap(x1, bx1) and _overlap(x2, bx2)


def rects_meeting(recs, X, Y):
    """X, Y: closed intervals (iv.mpf([lo, hi])) in Lorenz x, y on z = 27.
    Returns (list, box_in_N): list of dicts, one per grid cell of N that may meet the box (a superset of
    those that do, by rounding only), each with the actual cell location, the ResultFile record (which is
    that of the cell or of its S-image) and the cone; box_in_N is True if every grid cell that may meet the
    box is a cell of N (then the box lies in N)."""
    bx1, bx2 = lorenz_to_tucker(X, Y)
    ulo = int(mp.floor(bx1.a * 256)) - 2
    uhi = int(mp.ceil(bx1.b * 256)) + 2
    vlo = int(mp.floor(bx2.a * 256)) - 2
    vhi = int(mp.ceil(bx2.b * 256)) + 2
    out, all_in = [], True
    for cu in range(ulo | 1, uhi + 1, 2):
        for cv in range(vlo | 1, vhi + 1, 2):
            if not cell_meets_box(cu, cv, X, Y):
                continue
            if (cu, cv) in recs:
                r, sgn = recs[(cu, cv)], +1
            elif (-cu, -cv) in recs:
                r, sgn = recs[(-cu, -cv)], -1
            else:
                all_in = False
                continue
            out.append(dict(cell=(cu, cv), listed_as=(r['u'], r['v']), S_image=(sgn < 0), rec=r,
                            cone_deg=(r['a'], r['b']), cone_lorenz=cone_lorenz(r)))
    return out, all_in


# ---------------------------------------------------------------- the cone

def cone_angles(rec):
    """[a, b] in radians as enclosing intervals of the two endpoints"""
    return iv.mpf(rec['a']) * DEG, iv.mpf(rec['b']) * DEG


def cone_lorenz(rec):
    """C(r) in Lorenz tangent coordinates: the closed double sector between the two boundary lines
    spanned by e_a = M(cos a, sin a), e_b = M(cos b, sin b), M = [[1, 1], [K2, K3]], the sector of angle
    < 180 deg (image of [a, b] under M).  Equivalently (a, b in (-45, 90) deg on all lines of the file, so
    dx != 0 on the cone):  C(r) = {0} u {(dx, dy) : dx != 0, s_lo <= dy/dx <= s_hi},
    s(th) = (K2 + K3 tan th)/(1 + tan th) is decreasing, s_lo = s(b), s_hi = s(a)."""
    A, B = cone_angles(rec)
    require(A.a > -45 * DEG.b and B.b < 90 * DEG.a, 'sector angles not in (-45, 90) deg')
    ea = tucker_to_lorenz(iv.cos(A), iv.sin(A))
    eb = tucker_to_lorenz(iv.cos(B), iv.sin(B))
    ta, tb = iv.tan(A), iv.tan(B)
    s_hi = (K2 + K3 * ta) / (1 + ta)
    s_lo = (K2 + K3 * tb) / (1 + tb)
    return dict(e_a=ea, e_b=eb, slope_lo=s_lo, slope_hi=s_hi)
