#!/usr/bin/env python3
# Copyright (c) 2026 XTT. Released under Apache 2.0 license as described in the file LICENSE.
"""Every certified hit box h_k of W^u(0)+ on {z = 27} lies inside Tucker's N (ResultFile and its S-image).

Usage: python3 -I hits_in_N.py <ResultFile> <engine log> [<engine log> ...]

Tucker's coordinates (separation_check.py, sympy-checked): x = x1 + x2, y = K2 x1 + K3 x2, T = sqrt(1201),
K2 = (9 + T)/20, K3 = (9 - T)/20, so x1 = (y - K3 x)/(K2 - K3), x2 = x - x1. A line "u v 8" of ResultFile is the
rectangle 2^-8 [u-1, u+1] x [v-1, v+1]; N is the union of these and their images (u, v) -> (-u, -v).
All u, v are odd (checked below), so the rectangles are the cells of the grid 2^-8 (2Z) x 2^-8 (2Z): a box lies in N
iff every grid cell it meets is listed. Interval arithmetic: mpmath.iv at 60 digits, log endpoints widened outward.
Also: N lies in {xy < 72}, the downward-crossing region, so every point of an orbit in N is a downward crossing.
Controls that must fail: the point (0, 0) on z = 27; the equilibrium C+ = (6 sqrt 2, 6 sqrt 2); and each hit box
moved onto the line y = x (x and y both replaced by their mean), which no rectangle meets (separation_check.py).
"""
import re
import sys
import hashlib
from mpmath import iv, mp

iv.dps = 60


def require(ok, what):
    if not ok:
        print('RESULT NOT CERTIFIED:', what)
        sys.exit(1)

T = iv.sqrt(1201)
K2 = (9 + T) / 20
K3 = (9 - T) / 20

def load(path):
    raw = open(path, 'rb').read()
    cells = set()
    for line in raw.decode().splitlines():
        f = line.split()
        if not f:
            continue
        u, v, s = int(f[0]), int(f[1]), int(f[2])
        require(s == 8 and u % 2 and v % 2, 'ResultFile cell format: ' + line[:40])
        cells.add((u, v)); cells.add((-u, -v))
    return hashlib.sha256(raw).hexdigest(), cells

def in_N(xi, yi, cells):
    """xi, yi: mpmath iv intervals for x, y. Returns (inside, list of cells met)."""
    x1 = (yi - K3 * xi) / (K2 - K3)
    x2 = xi - x1
    U, V = 256 * x1, 256 * x2
    import math
    def odd_centres(I):
        a, b = float(I.a), float(I.b)
        lo = math.floor((a - 1) / 2) * 2 + 1 - 2
        hi = math.ceil((b + 1) / 2) * 2 + 1 + 2
        return [c for c in range(lo, hi + 1, 2) if (c + 1) >= I.a and (c - 1) <= I.b]
    met = [(u, v) for u in odd_centres(U) for v in odd_centres(V)]
    require(met, 'empty cell list')
    return all(m in cells for m in met), met

def boxes(path):
    out = []
    for line in open(path):
        m = re.match(r'hit (\d+) .*? x=\[([^\]]+)\] y=\[([^\]]+)\]', line)
        if not m:
            continue
        k = int(m.group(1))
        def parse(s):
            if '+/-' in s:
                c, r = s.split('+/-')
                c, r = iv.mpf(c.strip()), iv.mpf(r.strip())
                r = r * (1 + iv.mpf('1e-6')) + iv.mpf('1e-15')
                return iv.mpf([(c - r).a, (c + r).b])
            a, b = [iv.mpf(t.strip()) for t in s.split(',')]
            w = iv.mpf('1e-13')
            return iv.mpf([(a - w).a, (b + w).b])
        out.append((k, parse(m.group(2)), parse(m.group(3))))
    return out

def main():
    h, cells = load(sys.argv[1])
    print('ResultFile sha256', h, 'cells in N', len(cells))
    allok = True
    for log in sys.argv[2:]:
        bs = boxes(log)
        require(len(bs) == 27, '%s: %d hit boxes, not 27' % (log, len(bs)))
        ok = True
        ctrl_fail = 0
        for k, xi, yi in bs:
            inside, met = in_N(xi, yi, cells)
            ok &= inside
            print(f'{log.split("/")[-1]} hit {k:2d} in N: {inside} cells met {len(met)}')
            mid = (xi + yi) / 2
            cin, _ = in_N(mid, mid, cells)
            ctrl_fail += (not cin)
        print(f'{log}: all 27 hits in N: {ok}; control (hits moved onto y = x) rejected {ctrl_fail}/27')
        allok &= ok and ctrl_fail == 27
    for name, (xi, yi) in {'origin': (iv.mpf(0), iv.mpf(0)),
                           'C+': (6 * iv.sqrt(2), 6 * iv.sqrt(2))}.items():
        cin, _ = in_N(xi, yi, cells)
        print(f'control {name} in N: {cin} (must be False)')
        allok &= not cin
    # N lies in the downward-crossing region: x*y - 72 < 0 on every cell (z' = xy - beta*27 on z = 27).
    worst = None
    for (u, v) in cells:
        x1 = iv.mpf([u - 1, u + 1]) / 256
        x2 = iv.mpf([v - 1, v + 1]) / 256
        x = x1 + x2
        y = K2 * x1 + K3 * x2
        q = x * y - 72
        worst = q.b if worst is None or q.b > worst else worst
    down = worst < 0
    print(f'N in {{xy < 72}}: {down} (max of upper bounds of xy - 72 over cells: {float(worst):.4f})')
    # control: the same test on the cells shifted onto C+ must fail
    c = iv.mpf(6) * iv.sqrt(2)
    x1c = (c - K3 * c) / (K2 - K3)
    x2c = c - x1c
    q = (x1c + x2c + iv.mpf([-0.01, 0.01])) * (K2 * x1c + K3 * x2c + iv.mpf([-0.01, 0.01])) - 72
    print(f'control: a box around C+ satisfies xy < 72: {q.b < 0} (must be False)')
    allok &= down and not (q.b < 0)
    print('RESULT', 'CERTIFIED' if allok else 'NOT CERTIFIED')
    return 0 if allok else 1

if __name__ == '__main__':
    sys.exit(main())
