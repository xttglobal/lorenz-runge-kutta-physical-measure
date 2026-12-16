#!/usr/bin/env python3
# Copyright (c) 2026 XTT. Released under Apache 2.0 license as described in the file LICENSE.
"""N_R is a closed topological disc: an exact integer computation on Tucker's ResultFile.

Usage: python3 -I nr_disc.py [ResultFile]      (default ../tucker_data/ResultFile)

A line "u v 8 ..." of ResultFile is the closed cell 2^-8 [u-1, u+1] x [v-1, v+1] in Tucker's (x1, x2) on z = 27
(u, v odd on every line); N is the union of the listed cells and their images (u, v) -> (-u, -v) under S. In the
integer coordinates (u, v) a cell has the corners (u +- 1, v +- 1), and two cells share an edge iff their centres differ
by (+-2, 0) or (0, +-2). Checked, in integers:
  1. N has exactly two edge-connected components, each of 7259 cells, exchanged by S; N_R is the one whose cells have
     y - x < 0 at the centre (that the whole of each cell lies on one side of y = x is separation_check.py).
  2. For the closed squares of N_R: no pinch vertex (a grid vertex whose incident cells of N_R are exactly two
     diagonally opposite ones), the Euler characteristic n0 - n1 + n2 (vertices, edges, squares) of the square
     complex, and the number of edges that belong to exactly one cell.
The argument from these counts to "closed disc" is in the accompanying paper.
Controls that must fail the disc test: (i) N_R with one interior cell removed (Euler characteristic 0); (ii) N_R with
one cell added that meets it only at a vertex (two components, a pinch vertex); (iii) N_R with the two cells NW and SE
of an interior vertex removed (one component, a pinch vertex: the pinch test on an edge-connected set).
"""
import hashlib
import os
import sys

SHA = '1761265eb566d74cf1118af426538d57c5389011ca73b635f956d13ceea50046'
HERE = os.path.dirname(os.path.abspath(__file__))


def require(ok, what):
    if not ok:
        print('RESULT NOT CERTIFIED:', what)
        sys.exit(1)


def load(path):
    raw = open(path, 'rb').read()
    h = hashlib.sha256(raw).hexdigest()
    if h != SHA:
        raise SystemExit('ResultFile sha256 %s != %s' % (h, SHA))
    cells = set()
    for line in raw.decode().split('\n'):
        f = line.split()
        if not f:
            continue
        u, v, p = int(f[0]), int(f[1]), int(f[2])
        require(p == 8 and u % 2 == 1 and v % 2 == 1, 'ResultFile cell format: ' + line[:40])
        cells.add((u, v))
    return h, cells


def components(cells):
    comp, out = {}, []
    for c0 in sorted(cells):
        if c0 in comp:
            continue
        comp[c0] = len(out)
        cur, stack = [c0], [c0]
        while stack:
            u, v = stack.pop()
            for du, dv in ((2, 0), (-2, 0), (0, 2), (0, -2)):
                n = (u + du, v + dv)
                if n in cells and n not in comp:
                    comp[n] = len(out)
                    cur.append(n)
                    stack.append(n)
        out.append(set(cur))
    return out


def complex_stats(cells):
    """vertices n0, edges n1, squares n2, boundary edges, pinch vertices of the union of the closed squares."""
    verts, edges = set(), {}
    for (u, v) in cells:
        for du in (-1, 1):
            for dv in (-1, 1):
                verts.add((u + du, v + dv))
        for e in ((u, v - 1), (u, v + 1), (u - 1, v), (u + 1, v)):   # edge midpoints
            edges[e] = edges.get(e, 0) + 1
    pinch = 0
    for (a, b) in verts:
        q = [(a + du, b + dv) in cells for du, dv in ((1, 1), (-1, 1), (-1, -1), (1, -1))]   # quadrants in cyclic order
        if sum(q) == 2 and q[0] == q[2]:
            pinch += 1
    bd = sum(1 for k in edges.values() if k == 1)
    return len(verts), len(edges), len(cells), bd, pinch


def is_disc(cells):
    comps = components(cells)
    n0, n1, n2, bd, pinch = complex_stats(cells)
    chi = n0 - n1 + n2
    return (len(comps) == 1 and pinch == 0 and chi == 1), (len(comps), n0, n1, n2, chi, bd, pinch)


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, '..', 'tucker_data', 'ResultFile')
    h, F0 = load(path)
    N = F0 | {(-u, -v) for (u, v) in F0}
    print('ResultFile sha256 %s: %d lines, N has %d cells' % (h, len(F0), len(N)))
    comps = components(N)
    T2 = 1201
    def side_neg(c):     # sign of 20 (y - x) = (sqrt1201 - 11) u - (sqrt1201 + 11) v at the centre, exactly
        u, v = c
        p, q = -11 * u - 11 * v, u - v          # 20 (y - x) = p + q sqrt(1201)
        if q == 0:
            return p < 0
        if q > 0:                                # p + q r < 0 iff q r < -p
            return -p > 0 and q * q * T2 < p * p
        return p < 0 or p * p < q * q * T2       # q < 0: q r < -p
    ok = len(comps) == 2 and all(len(c) == 7259 for c in comps)
    NR = [c for c in comps if all(side_neg(x) for x in c)]
    ok = ok and len(NR) == 1
    NR = NR[0] if ok else set()
    ok = ok and {(-u, -v) for (u, v) in NR} == (N - NR)
    print('edge-connected components of N: %d, sizes %s; N_R (centres in {y < x}) found: %s; S(N_R) = N minus N_R: %s'
          % (len(comps), sorted(len(c) for c in comps), bool(NR), ok))
    disc, (nc, n0, n1, n2, chi, bd, pinch) = is_disc(NR)
    print('N_R: components %d  vertices %d  edges %d  squares %d  Euler characteristic %d  boundary edges %d  '
          'pinch vertices %d' % (nc, n0, n1, n2, chi, bd, pinch))
    print('N_R is a closed topological disc: %s' % disc)
    # controls
    interior = sorted(c for c in NR if all((c[0] + du, c[1] + dv) in NR
                                           for du in (-2, 0, 2) for dv in (-2, 0, 2)))
    c1 = set(NR) - {interior[len(interior) // 2]}
    d1, s1 = is_disc(c1)
    print('control (i) one interior cell %s removed: disc %s (must be False), Euler characteristic %d'
          % (interior[len(interior) // 2], d1, s1[4]))
    cand = None
    for (u, v) in sorted(NR):
        for du, dv in ((2, 2), (2, -2), (-2, 2), (-2, -2)):
            n = (u + du, v + dv)
            if n not in N and (u + du, v) not in NR and (u, v + dv) not in NR and \
                    all((n[0] + a, n[1] + b) not in NR for a, b in ((2, 0), (-2, 0), (0, 2), (0, -2))):
                cand = n
                break
        if cand:
            break
    c2 = set(NR) | {cand}
    d2, s2 = is_disc(c2)
    print('control (ii) cell %s added at a vertex only: disc %s (must be False), components %d, pinch vertices %d'
          % (cand, d2, s2[0], s2[6]))
    # (iii): a grid vertex all of whose eight neighbouring cells (the 4 x 4 block around it) lie in N_R; remove the
    # cells NW and SE of it
    w = None
    for (u, v) in sorted(NR):          # (u, v) is the cell NE of the vertex (u - 1, v - 1)
        if all((u + du, v + dv) in NR for du in (-4, -2, 0, 2) for dv in (-4, -2, 0, 2)):
            w = (u - 1, v - 1)
            break
    require(w is not None, 'no interior vertex for control (iii)')
    c3 = set(NR) - {(w[0] - 1, w[1] + 1), (w[0] + 1, w[1] - 1)}
    d3, s3 = is_disc(c3)
    print('control (iii) cells NW and SE of the vertex %s removed: disc %s (must be False), components %d, '
          'pinch vertices %d, Euler characteristic %d' % (w, d3, s3[0], s3[6], s3[4]))
    allok = ok and disc and not d1 and not d2 and not d3 and s3[0] == 1 and s3[6] == 1
    print('RESULT %s' % ('CERTIFIED' if allok else 'NOT CERTIFIED'))
    sys.exit(0 if allok else 1)


if __name__ == '__main__':
    main()
