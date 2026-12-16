#!/bin/bash
# Copyright (c) 2026 XTT. Released under Apache 2.0 license as described in the file LICENSE.
# (A3) in-N check: the downward crossings of Σ certified by run_a3.sh lie in Tucker's N (closed ResultFile cells and
# their S-images). Curve: X̄_R minus W3, adaptive, order 20. Faces: x1 = +-1/100, x3 in [-1/4, 1] (orbits from the top
# face cannot reach x3 < -1/4 inside Q: x3' = xy + 2/3 > 0 on {x3 = -1/4} in Q, a3_x3bound.py). Control: the whole
# face x1 = 1/100 must fail.  Run from certificates/, after fetch_tucker.sh:  bash h0/run_a3_inN.sh
# Logs in h0/out/a3_inN/ (summary run_a3_inN.log).  Exit 0 iff the four checks are CERTIFIED and the control is not.
set -u
cd "$(dirname "$0")/.." || exit 2
D=h0; L=$D/out/a3_inN; B=$D/build/inN; mkdir -p "$L" "$B"
CAPD=${CAPD_PREFIX:-$HOME/.local}
RF=tucker_data/ResultFile
exec > >(tee "$L/run_a3_inN.log") 2>&1; TEE=$!
sha256sum $D/a3_cover.cpp $D/a3_cover_inN.cpp $D/a3_cover_curve.py $D/a3_window_prep_lib.py $D/a3_x3bound.py $D/centre_curve.py \
  $D/centre_curve.txt $D/run_a3_inN.sh $RF
g++ --version | head -1
python3 -I -c 'import sys, mpmath; print("python", sys.version.split()[0], "mpmath", mpmath.__version__)'
for p in a3_cover a3_cover_inN; do
  g++ -I"$CAPD/include" -std=c++17 -O2 -frounding-math -D__USE_FILIB__ -DFILIB_EXTENDED -DFILIB_HAVE_SSE \
    -o "$B/$p" "$D/$p.cpp" -L"$CAPD/lib" -lcapd -lfilib || exit 3
done
ok=1
python3 -I $D/a3_x3bound.py > "$L/a3_x3bound.log" 2>&1; r=$?
echo "x3' > 0 on {x3 = -1/4} in Q: $(tail -n 1 "$L/a3_x3bound.log")"; { [ $r = 0 ] && [ "$(tail -n 1 "$L/a3_x3bound.log")" = "RESULT: CERTIFIED" ]; } || ok=0
mkdir -p "$L/coverN_o20"
A3_ROUNDS=20 A3_RF=$RF python3 -I $D/a3_cover_curve.py "$B/a3_cover" 20 "$L/coverN_o20" > "$L/a3_cover_curve_inN_o20.log" 2>&1; r=$?
echo "curve in N: $(tail -n 1 "$L/a3_cover_curve_inN_o20.log")"; { [ $r = 0 ] && [ "$(tail -n 1 "$L/a3_cover_curve_inN_o20.log")" = "RESULT: CERTIFIED" ]; } || ok=0
for sg in 1 -1; do
  A3_X3LO=-0.25 A3_RF=$RF "$B/a3_cover_inN" face $sg 1/100 1 64 64 2 20 > "$L/a3_face_${sg}_inN_x3lo_o20.log" 2>&1; r=$?
  echo "face $sg in N: $(tail -n 1 "$L/a3_face_${sg}_inN_x3lo_o20.log")"; { [ $r = 0 ] && [ "$(tail -n 1 "$L/a3_face_${sg}_inN_x3lo_o20.log")" = CERTIFIED ]; } || ok=0
done
# control: on the whole face the test must fail (boxes low on the face return to Σ outside N or not at all);
# the boxes that fail are listed in the log
A3_RF=$RF "$B/a3_cover_inN" face 1 1/100 1 64 64 2 20 > "$L/a3_face_1_inN_fullface_ctrl.log" 2>&1; r=$?
echo "control, whole face 1: $(tail -n 1 "$L/a3_face_1_inN_fullface_ctrl.log")"; { [ $r = 1 ] && [[ "$(tail -n 1 "$L/a3_face_1_inN_fullface_ctrl.log")" == "NOT CERTIFIED"* ]]; } || ok=0
echo "elapsed $SECONDS s"
echo "ALL: $([ $ok = 1 ] && echo AS EXPECTED || echo UNEXPECTED)"
exec 1>&- 2>&-; wait $TEE
[ $ok = 1 ]
