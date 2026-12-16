#!/usr/bin/env python3
# Copyright (c) 2026 XTT. Released under Apache 2.0 license as described in the file LICENSE.
"""Tucker's N_R as a set of grid cells, with each cell's cone; shared by the scripts of this directory.

Cells: 2^-8 [u-1, u+1] x [v-1, v+1] in Tucker's (x1, x2) on z = 27 (u, v odd); N = listed cells and their S-images
(u, v) -> (-u, -v), same cone [a, b] (degrees, ResultFile cols 6-7).  Lorenz x = x1 + x2,
y = K2 x1 + K3 x2.  N_R := the edge-connected component of N all of whose cell centres lie in {y < x}.  The
components are found exactly (integer adjacency); the side of each centre is tested in floating point, and load_NR
requires exactly two components, one with every centre in {y < x} and the other with none.  Since the two components
are exchanged by S, this picks the component that itinerary/nr_disc.py identifies with an exact test.

Cell x-range (exact): [(u + v - 2)/256, (u + v + 2)/256].
"""
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'd_statement'))
import tucker_cone as tc            # noqa: E402  (sha256-checked loader, interval cone)

T = math.sqrt(1201.0)
K2 = (9 + T) / 20
K3 = (9 - T) / 20
DK = K2 - K3


def require(ok, what):
    if not ok:
        raise SystemExit('NOT CERTIFIED: ' + what)


def load_NR():
    """returns recs (tucker_cone.load) and NR: dict (u, v) actual location -> record, for the cells of N_R."""
    recs = tc.load()
    allc = {}
    for (u, v), r in recs.items():
        allc[(u, v)] = r
        allc[(-u, -v)] = r
    # components by edge adjacency
    comp = {}
    lab = 0
    for c0 in allc:
        if c0 in comp:
            continue
        lab += 1
        stack = [c0]
        comp[c0] = lab
        while stack:
            u, v = stack.pop()
            for d in ((2, 0), (-2, 0), (0, 2), (0, -2)):
                n = (u + d[0], v + d[1])
                if n in allc and n not in comp:
                    comp[n] = lab
                    stack.append(n)
    require(lab == 2, 'N does not have two components')
    # which label is in {y < x}: y - x = (K2 - 1) x1 + (K3 - 1) x2 at the cell centre
    def side(c):
        u, v = c
        return (K2 - 1) * u + (K3 - 1) * v
    labs = {}
    for c, l in comp.items():
        labs.setdefault(l, []).append(side(c) < 0)
    lr = [l for l, s in labs.items() if all(s)]
    require(len(lr) == 1 and all(not any(s) for l, s in labs.items() if l != lr[0]), 'side of the components')
    NR = {c: allc[c] for c, l in comp.items() if l == lr[0]}
    require(len(NR) == 7259 and all((-u, -v) not in NR for (u, v) in NR), 'N_R has not 7259 cells')
    return recs, NR


def xrange_cell(c):
    u, v = c
    return (u + v - 2) / 256.0, (u + v + 2) / 256.0
