#!/usr/bin/env python3
# Copyright (c) 2026 XTT. Released under Apache 2.0 license as described in the file LICENSE.
"""(A3) item (iii): cover X̄_R minus the window W = s~ +- 2^-23 by boxes with a certified first downward return to Σ.
Pieces are dyadic; geometric (16 per dyadic shell s~ +- [2^j, 2^(j+1)]) near W, then bisected where CAPD fails, up to
--maxsplit times. Exact spline ranges from centre_curve.Curve, rounded outward (a3_window_prep conventions).
usage: a3_cover_curve.py <a3_cover binary> <order> <outdir>
Writes <outdir>/a3_cover_curve_pieces.txt (the final cover). The verdict requires of the last run of the binary over the
whole cover: exit status 0, the summary line "pieces <number of pieces> bad 0 ...", and the last line CERTIFIED; and of the
cover: dyadic pieces that abut exactly, from x_a' to x_b', with the window W as the only gap.
Any other outcome of the binary (a crash, a missing verdict, a wrong piece count) ends the run NOT CERTIFIED."""
import sys, os, math, subprocess
from fractions import Fraction as Fr
D = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, D)
from centre_curve import Curve
from a3_window_prep_lib import down, up
C, sha = Curve.read(os.path.join(D, 'centre_curve.txt'))
BIN, ORD, OUT = sys.argv[1], sys.argv[2], sys.argv[3]
XA, XB = Fr(-87269, 16384), Fr(127673, 16384)
SC, HW = Fr(12754359902783, 4398046511104), Fr(1, 2 ** 23)

def shells(lo_edge, far, sgn):
    edges = [lo_edge]; j = -23
    while True:
        a, b = SC + sgn * Fr(2) ** j, SC + sgn * Fr(2) ** (j + 1)
        for k in range(1, 17):
            t = a + (b - a) * k / 16
            if (t - far) * sgn >= 0:
                edges.append(far); return edges
            edges.append(t)
        j += 1

def require(ok, what):
    if not ok:
        print("RESULT: NOT CERTIFIED:", what, flush=True)
        sys.exit(1)

def line(a, b):
    y0, y1 = C.value_range(a, b); d0, d1 = C.deriv_range(a, b)
    require(a < b and Fr(float(a)) == a and Fr(float(b)) == b, "piece ends must be exact doubles")
    return f"{float(a)!r} {float(b)!r} {down(y0)!r} {up(y1)!r} {down(d0)!r} {up(d1)!r}\n"

def run(pieces, path):
    with open(path, 'w') as f:
        f.write(f"# centre_curve.txt sha256 {sha}\n")
        for a, b in pieces: f.write(line(a, b))
    r = subprocess.run([BIN, 'curve', path, ORD], capture_output=True, text=True)
    out = r.stdout.splitlines()
    bad = [int(l.split()[1]) for l in out if l.startswith('BAD')]
    summ = [l for l in out if l.startswith('pieces ')]
    require(r.returncode in (0, 1), "a3_cover exited with status %d" % r.returncode)
    require(len(summ) == 1 and summ[0].startswith("pieces %d bad %d " % (len(pieces), len(bad))),
            "a3_cover summary line missing or with a wrong piece count")
    require(out[-1] == ("CERTIFIED" if r.returncode == 0 else "NOT CERTIFIED: %d pieces" % len(bad))
            and (r.returncode == 0) == (not bad), "a3_cover verdict inconsistent with its exit status")
    return bad, r.returncode, out

right = shells(SC + HW, XB, +1); left = shells(SC - HW, XA, -1)
pieces = list(zip(right[:-1], right[1:])) + [(b, a) for a, b in zip(left[:-1], left[1:])]
pieces.sort()
tmp = os.path.join(OUT, 'a3_cover_tmp.txt')
for rnd in range(int(os.environ.get("A3_ROUNDS", "12"))):
    bad, rc, out = run(pieces, tmp)
    print(f"round {rnd}: {len(pieces)} pieces, {len(bad)} bad", flush=True)
    if not bad: break
    bs = set(bad); new = []
    for k, (a, b) in enumerate(pieces):
        if k in bs: m = (a + b) / 2; new += [(a, m), (m, b)]
        else: new.append((a, b))
    pieces = new
final = os.path.join(OUT, 'a3_cover_curve_pieces.txt')
bad, rc, out = run(pieces, final)
print("last run of a3_cover over the final cover: exit status %d; its last lines:" % rc)
for l in out[-3:]:
    print("  " + l)
final_ok = rc == 0 and out[-1] == "CERTIFIED" and any(l.startswith("pieces %d bad 0 " % len(pieces)) for l in out)
lo_ok = pieces[0][0] == XA and pieces[-1][1] == XB
gap = [(a, b) for (x, a), (b, y) in zip(pieces[:-1], pieces[1:]) if a != b]
print(f"final: {len(pieces)} pieces, bad {len(bad)}; ends [{pieces[0][0]}, {pieces[-1][1]}] = [x_a', x_b']: {lo_ok}; "
      f"only gap {gap} (must be W = [{SC - HW}, {SC + HW}])")
ok = final_ok and not bad and lo_ok and gap == [(SC - HW, SC + HW)]
print("RESULT:", "CERTIFIED" if ok else "NOT CERTIFIED")
sys.exit(0 if ok else 1)
