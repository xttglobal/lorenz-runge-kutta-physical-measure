#!/bin/bash
# Copyright (c) 2026 XTT. Released under Apache 2.0 license as described in the file LICENSE.
# Build one engine and run its certification and its controls; each run's output goes to itinerary/out/<name>.log,
# this summary to itinerary/out/run_engine_<engine>.log.  Run from certificates/:  bash itinerary/run_engine.sh capd
# usage: run_engine.sh capd|capd_alt|arb
# Exit 0 iff every run ends as expected: the main run CERTIFIED, every control NOT CERTIFIED at the stated place,
# every comparison run CERTIFIED.
set -u
cd "$(dirname "$0")/.." || exit 2
case "${1:-}" in capd|capd_alt|arb) ;; *) echo "usage: run_engine.sh capd|capd_alt|arb"; exit 2 ;; esac
D=itinerary; B=$D/build/$1; L=$D/out; mkdir -p "$B" "$L"   # one build directory per engine
CAPD=${CAPD_PREFIX:-$HOME/.local}
exec > >(tee "$L/run_engine_$1.log") 2>&1; TEE=$!
P="R$(printf 'L%.0s' {1..25})R"          # h1 in {y<x}, h2..h26 in {y>x}, h27 in {y<x}
PM="L$(printf 'R%.0s' {1..25})L"         # its mirror image under S
PBAD="R$(printf 'L%.0s' {1..26})"        # control: asserts h2..h27 in {y>x}
allok=1
run() { # name expect(C|N) expected-failure-substring args...
  local name=$1 exp=$2 where=$3; shift 3
  echo "== $name: $BIN $*"
  "$BIN" "$@" > "$L/$name.log" 2>&1
  local last; last=$(tail -1 "$L/$name.log")
  local ok=0
  if [ "$exp" = C ] && [ "$last" = CERTIFIED ]; then ok=1; fi
  if [ "$exp" = N ] && [[ "$last" == "NOT CERTIFIED"* ]] && [[ "$last" == *"$where"* ]]; then ok=1; fi
  echo "   -> $last   [expected $exp${where:+ at '$where'}: $([ $ok = 1 ] && echo as expected || echo UNEXPECTED)]"
  [ $ok = 1 ] || allok=0
}
sha256sum $D/capd_itinerary.cpp $D/arb_itinerary.c $D/run_engine.sh
case "$1" in
  capd|capd_alt)
    g++ --version | head -1
    g++ -I"$CAPD/include" -std=c++17 -O2 -frounding-math -D__USE_FILIB__ -DFILIB_EXTENDED -DFILIB_HAVE_SSE \
      -o "$B/capd_itinerary" "$D/capd_itinerary.cpp" -L"$CAPD/lib" -lcapd -lfilib || exit 3
    BIN=$B/capd_itinerary
    if [ "$1" = capd ]; then
      #            rho_lo rho_hi zsec order delta etas etaz q nret set side pattern
      run capd_main            C ""        28 28 27 20 1e-6 1e-18 1e-12 1 27 rect2 1 "$P"
      run capd_ctrl_mirror     C ""        28 28 27 20 1e-6 1e-18 1e-12 1 27 rect2 -1 "$PM"
      run capd_ctrl_pattern    N "hit 27 pattern" 28 28 27 20 1e-6 1e-18 1e-12 1 27 rect2 1 "$PBAD"
      run capd_ctrl_homoclinic N "exception" 13.92655740 13.92655742 20 20 1e-6 1e-13 1e-12 1 2 rect2 1 "??"
      run capd_cmp_below       C ""        13.92650000 13.92650002 20 20 1e-6 1e-13 1e-12 1 2 rect2 1 "RR"
      run capd_cmp_above       C ""        13.92660000 13.92660002 20 20 1e-6 1e-13 1e-12 1 2 rect2 1 "RL"
      # controls of the block: eta_z = 1e-15 (sign of z' lost on the z-faces), eta_s = 1e-6, q = 1/2 (q < 1)
      run capd_ctrl_block_etaz N "block check failed" 28 28 27 20 1e-6 1e-18 1e-15 1 27 rect2 1 "$P"
      run capd_ctrl_block_etas N "block check failed" 28 28 27 20 1e-6 1e-6 1e-12 1 27 rect2 1 "$P"
      run capd_ctrl_block_q    N "block check failed" 28 28 27 20 1e-6 1e-18 1e-12 0.5 27 rect2 1 "$P"
    else
      run capd_alt             C ""        28 28 27 30 1e-5 1e-15 1e-10 3 27 horect2 1 "$P"
      run capd_alt_ctrl_pattern N "hit 27 pattern" 28 28 27 30 1e-5 1e-15 1e-10 3 27 horect2 1 "$PBAD"
    fi ;;
  arb)
    gcc --version | head -1; echo "flint $(pkg-config --modversion flint 2>/dev/null)"
    gcc -O2 -o "$B/arb_itinerary" "$D/arb_itinerary.c" -lflint -lmpfr -lgmp -lm || exit 3
    BIN=$B/arb_itinerary
    #            rho_lo rho_hi zsec N h_inv m delta etas etaz q nret side pattern
    run arb_main             C ""        28 28 27 24 128 64 1e-7 1e-20 1e-14 2 27 1 "$P"
    run arb_ctrl_mirror      C ""        28 28 27 24 128 64 1e-7 1e-20 1e-14 2 27 -1 "$PM"
    run arb_ctrl_pattern     N "hit 27 pattern" 28 28 27 24 128 64 1e-7 1e-20 1e-14 2 27 1 "$PBAD"
    run arb_ctrl_homoclinic  N "blew up" 13.92655740 13.92655742 20 24 128 64 1e-7 1e-13 1e-14 2 2 1 "??"
    run arb_cmp_below        C ""        13.92650000 13.92650002 20 24 128 64 1e-7 1e-13 1e-14 2 2 1 "RR"
    run arb_cmp_above        C ""        13.92660000 13.92660002 20 24 128 64 1e-7 1e-13 1e-14 2 2 1 "RL"
    ;;
esac
echo "elapsed $SECONDS s"
echo "ALL $([ $allok = 1 ] && echo AS EXPECTED || echo NOT AS EXPECTED)"
exec 1>&- 2>&-; wait $TEE
[ $allok = 1 ]
