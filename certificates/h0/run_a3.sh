#!/bin/bash
# Copyright (c) 2026 XTT. Released under Apache 2.0 license as described in the file LICENSE.
# (A3) items (a)-(d): isolating block at 0 (mpmath iv), the window W3 = s~ +- 2^-23 of X̄_R mapped to the top face
# {x3 = 1} of Q (CAPD), the rest of X̄_R and the exit faces of Q returning to Σ, with controls.
# Run from certificates/:  bash h0/run_a3.sh        logs in h0/out/a3/ (summary run_a3.log)
# Exit 0 iff every check exits 0 and ends CERTIFIED and every control exits 1 and ends NOT CERTIFIED.
set -u
cd "$(dirname "$0")/.." || exit 2
D=h0; L=$D/out/a3; B=$D/build; mkdir -p "$L" "$B"
CAPD=${CAPD_PREFIX:-$HOME/.local}
exec > >(tee "$L/run_a3.log") 2>&1; TEE=$!
allok=1
check() { # name expect(C|N) exit-status log
  local name=$1 exp=$2 r=$3 log=$4 last; last=$(tail -n 1 "$log")
  if { [ "$exp" = C ] && [ "$r" = 0 ] && [[ "$last" == "RESULT: CERTIFIED" || "$last" == CERTIFIED ]]; } ||
     { [ "$exp" = N ] && [ "$r" = 1 ] && [[ "$last" == "NOT CERTIFIED"* || "$last" == "RESULT: NOT CERTIFIED"* ]]; }
  then echo "   $name -> $last [as expected]"; else echo "   $name -> $last (exit $r) [UNEXPECTED, expected $exp]"; allok=0; fi; }
sha256sum $D/a3_block.py $D/a3_window.cpp $D/a3_window_prep.py $D/a3_window_prep_lib.py $D/a3_cover.cpp $D/a3_cover_curve.py \
  $D/centre_curve.py $D/centre_curve.txt $D/run_a3.sh
g++ --version | head -1
python3 -I -c 'import sys, mpmath, sympy; print("python", sys.version.split()[0], "mpmath", mpmath.__version__, "sympy", sympy.__version__)'
for p in a3_window a3_cover; do
  g++ -I"$CAPD/include" -std=c++17 -O2 -frounding-math -D__USE_FILIB__ -DFILIB_EXTENDED -DFILIB_HAVE_SSE \
    -o "$B/$p" "$D/$p.cpp" -L"$CAPD/lib" -lcapd -lfilib || exit 3
done
# (a) block Q = [-1/100,1/100]^2 x [-1,1], V = diag(1, -1/4, -1/100); its two controls are inside the script
python3 -I $D/a3_block.py 1/100 1 1/4 1/100 6 > "$L/a3_block.log" 2>&1; check block C $? "$L/a3_block.log"
# (b) window: centre s~ = 12754359902783/2^42, half-width 2^-23, 256 pieces
SC=12754359902783/4398046511104; HW=1/8388608
python3 -I $D/a3_window_prep.py $SC $HW 256 "$L/a3_W_pieces.txt" > /dev/null || exit 3
python3 -I $D/a3_window_prep.py 12754360951359/4398046511104 $HW 256 "$L/a3_Wadj_pieces.txt" > /dev/null || exit 3  # SC + 2^-22: adjacent, no crossing
python3 -I $D/a3_window_prep.py 6379378974647/2199023255552 $HW 256 "$L/a3_Wshift_pieces.txt" > /dev/null || exit 3  # SC + 1e-3 (dyadic 2^-44)
for ord in 20 30; do
  "$B/a3_window" "$L/a3_W_pieces.txt" 0.01 1 0.5 1 $ord > "$L/a3_window_o$ord.log" 2>&1; check window_o$ord C $? "$L/a3_window_o$ord.log"
done
# controls: sides exchanged; window shifted by 1e-3 off the crossing; the adjacent window
"$B/a3_window" "$L/a3_W_pieces.txt" 0.01 1 0.5 1 20 swap > "$L/a3_window_ctrl_sides.log" 2>&1; check ctrl_sides N $? "$L/a3_window_ctrl_sides.log"
"$B/a3_window" "$L/a3_Wshift_pieces.txt" 0.01 1 0.5 1 20 > "$L/a3_window_ctrl_shift.log" 2>&1; check ctrl_shift N $? "$L/a3_window_ctrl_shift.log"
"$B/a3_window" "$L/a3_Wadj_pieces.txt" 0.01 1 0.5 1 20 > "$L/a3_window_ctrl_adjacent.log" 2>&1; check ctrl_adjacent N $? "$L/a3_window_ctrl_adjacent.log"
# (c) X̄_R minus W3: every piece returns downward to Σ (orders 20 and 30, each with its own adaptive cover)
for ord in 20 30; do
  mkdir -p "$L/cover_o$ord"
  python3 -I $D/a3_cover_curve.py "$B/a3_cover" $ord "$L/cover_o$ord" > "$L/a3_cover_curve_o$ord.log" 2>&1; check cover_curve_o$ord C $? "$L/a3_cover_curve_o$ord.log"
done
# control: the window W3 itself (it contains the point of Γ) must not be covered by returning boxes
"$B/a3_cover" curve "$L/a3_W_pieces.txt" 20 > "$L/a3_cover_ctrl_window.log" 2>&1; check cover_ctrl_window N $? "$L/a3_cover_ctrl_window.log"
# (d) the exit faces x1 = +-1/100 of Q, |x2| <= 1/100, |x3| <= 1: every box reaches a downward crossing of Σ
for sg in 1 -1; do for ord in 20 30; do
  "$B/a3_cover" face $sg 1/100 1 64 64 3 $ord > "$L/a3_face_${sg}_o$ord.log" 2>&1; check face_${sg}_o$ord C $? "$L/a3_face_${sg}_o$ord.log"
done; done
# control: the 'face' x1 = 0 (the boxes then lie in {x1 = 0}, and contain points of the z-axis, which tend to 0)
"$B/a3_cover" face 1 0 1 1 8 0 20 > "$L/a3_face_ctrl_zero.log" 2>&1; check face_ctrl_zero N $? "$L/a3_face_ctrl_zero.log"
echo "elapsed $SECONDS s"
echo "ALL: $([ $allok = 1 ] && echo AS EXPECTED || echo UNEXPECTED)"
exec 1>&- 2>&-; wait $TEE
[ $allok = 1 ]
