#!/bin/bash
# Copyright (c) 2026 XTT. Released under Apache 2.0 license as described in the file LICENSE.
# The (D) certificate for j = 9, 10, 11: build capd_dcert for one engine, run every stage and
# every control, each to d_statement/out/dcert_<engine>_<name>.log; then the Python stages (second N test of the
# chains, cones). This summary goes to d_statement/out/run_dcert_<engine>.log.
# Run from certificates/, after fetch_tucker.sh:  bash d_statement/run_dcert.sh main
# usage: run_dcert.sh main|alt
#   main: CAPD order 20, C0Rect2Set / C1Rect2Set;  alt: CAPD order 30, C0HORect2Set / C1HORect2Set
# Exit 0 iff every run ends as expected: each check CERTIFIED, each control NOT CERTIFIED at the stated place.
set -u
cd "$(dirname "$0")/.." || exit 2
E=${1:-none}
case "$E" in main|alt) ;; *) echo "usage: run_dcert.sh main|alt"; exit 2 ;; esac
D=d_statement; B=$D/build/$E; L=$D/out; mkdir -p "$B" "$L"
CAPD=${CAPD_PREFIX:-$HOME/.local}
exec > >(tee "$L/run_dcert_$E.log") 2>&1; TEE=$!
RF=tucker_data/ResultFile
PAR=$D/dcert_params.txt
NBOX=600; ALPHA=1e-2; H=5e-3; KAPPA=1
allok=1
check() { # name expect(C|N) expected-failure-substring logfile
  local name=$1 exp=$2 where=$3 log=$4 last ok=0
  last=$(tail -1 "$log")
  if [ "$exp" = C ] && [ "$last" = CERTIFIED ]; then ok=1; fi
  if [ "$exp" = N ] && [[ "$last" == "NOT CERTIFIED"* ]] && [[ "$last" == *"$where"* ]]; then ok=1; fi
  echo "   $name -> $last   [expected $exp${where:+ at '$where'}: $([ $ok = 1 ] && echo as expected || echo UNEXPECTED)]"
  [ $ok = 1 ] || allok=0
}
run() { # name expect where args...
  local name=$1 exp=$2 where=$3; shift 3
  local log=$L/dcert_${E}_$name.log
  echo "== $name: capd_dcert $*"
  "$B/capd_dcert" "$PAR" "$RF" "$E" "$@" > "$log" 2>&1
  check "$name" "$exp" "$where" "$log"
}
py() { # name expect where script args...
  local name=$1 exp=$2 where=$3; shift 3
  local log=$L/dcert_${E}_$name.log
  echo "== $name: python3 -I $*"
  python3 -I "$D/$1" "${@:2}" > "$log" 2>&1
  check "$name" "$exp" "$where" "$log"
}
echo "engine $E"
sha256sum $D/capd_dcert.cpp $D/dcert_params.txt $D/dcert_cone.py $D/dcert_chain_check.py \
  $D/tucker_cone.py $D/run_dcert.sh $RF
g++ --version | head -1
python3 -I -c 'import sys, mpmath; print("python", sys.version.split()[0], "mpmath", mpmath.__version__)'
g++ -I"$CAPD/include" -std=c++17 -O2 -frounding-math -D__USE_FILIB__ -DFILIB_EXTENDED -DFILIB_HAVE_SSE \
  -o "$B/capd_dcert" "$D/capd_dcert.cpp" -L"$CAPD/lib" -lcapd -lfilib || exit 3

# (a) p: Krawczyk, itinerary R L, hyperbolicity
run a                 C ""                 a 1e-9 0 RL
run a_ctrl_shift      N "krawczyk"         a 1e-9 10 RL
run a_ctrl_sides      N "itinerary box 0"  a 1e-9 0 LR
# (b) B = {|u|<=1e-4, |v|<=1e-7}: covering, cone condition (m = 2, gamma = 1), sides
run b                 C ""                 b 1e-4 1e-7 2 1 100 L
run b_ctrl_a1         N "B not in N_R"     b 1 1e-7 2 1 100 L
run b_ctrl_side       N "side of P(B)"     b 1e-4 1e-7 2 1 100 R
run b_ctrl_m5         N "cone condition"   b 1e-4 1e-7 5 1 100 L
export DCERT_COVER_FACTOR=2.5   # control: asks for more stretch than |lambda_u| = 2.17 gives
run b_ctrl_cover      N "covering E+"      b 1e-4 1e-7 2 1 100 L
unset DCERT_COVER_FACTOR
# (b) item 3: the chains, P^15 of NBOX boxes each; control: the itinerary with the sides exchanged
for j in 9 10 11; do
  run chain$j         C ""                 chain $j $NBOX 1e-4 1e-7 L "$L/dcert_${E}_chain$j.txt"
done
run chain_ctrl_side   N "step 1 side"      chain 9 10 1e-4 1e-7 R "$L/dcert_${E}_chainctrl.txt"
py chaincheck         C ""                 dcert_chain_check.py L "$L/dcert_${E}_chain9.txt" "$L/dcert_${E}_chain10.txt" "$L/dcert_${E}_chain11.txt"
py chaincheck_ctrl    N "step 1 side"      dcert_chain_check.py R "$L/dcert_${E}_chain9.txt"
# (c) item 1 and the data of item 2: D_j in int N, H_{j+1} in the inner box, [P], [DP] on 8 x 4 pieces, [P] in N
for j in 9 10 11; do
  run c$j             C ""                 c $j $ALPHA $H 8 4 "$L/dcert_${E}_c$j.json"
done
run gl_ctrl           N "exception (Gamma_L)" gl 1e-3
run c9_ctrl_alpha     N "D not in int N"   c 9 1e-1 $H 8 4 "$L/dcert_${E}_c9ctrl.json"
# (c) item 2: the cone stage; controls kappa = 0 and the cones rotated by 10 degrees
CJ="$L/dcert_${E}_c9.json $L/dcert_${E}_c10.json $L/dcert_${E}_c11.json"
py cone               C ""                 dcert_cone.py $KAPPA 0 $CJ
py cone_ctrl_kappa0   N "undetermined"     dcert_cone.py 0 0 $CJ
py cone_ctrl_rot10    N "not in the interior" dcert_cone.py $KAPPA 10 $CJ
# (d) the crossing; controls: other centres, and H below the offset of the crossing from h_{j+1}
CH="$L/dcert_${E}_chain9.txt $L/dcert_${E}_chain10.txt $L/dcert_${E}_chain11.txt"
for j in 9 10 11; do
  run d$j             C ""                 d $j $ALPHA $H "$L/dcert_${E}_chain$j.txt"
  run d${j}_ctrl_H1e-3 N "no chain crosses" d $j $ALPHA 1e-3 "$L/dcert_${E}_chain$j.txt"
done
run d_ctrl_h2beyond   N "no chain crosses" d h2beyond $ALPHA $H $CH
run d_ctrl_tplus      N "no chain crosses" d tplus $ALPHA $H $CH
gzip -f "$L"/dcert_${E}_chain9.txt "$L"/dcert_${E}_chain10.txt "$L"/dcert_${E}_chain11.txt "$L"/dcert_${E}_chainctrl.txt
echo "elapsed $SECONDS s"
echo "ALL $([ $allok = 1 ] && echo AS EXPECTED || echo NOT AS EXPECTED)"
exec 1>&- 2>&-; wait $TEE
[ $allok = 1 ]
