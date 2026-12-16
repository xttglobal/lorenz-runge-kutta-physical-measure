#!/bin/bash
# Copyright (c) 2026 XTT. Released under Apache 2.0 license as described in the file LICENSE.
# (A4): W^ss(0) misses cl N.  Run from certificates/, after fetch_tucker.sh:  bash h0/run_a4.sh
# Logs in h0/out/a4/ (summary a4_run.log).  Exit 0 iff every check is CERTIFIED and every control is NOT CERTIFIED.
set -u
cd "$(dirname "$0")/.." || exit 2
D=h0; L=$D/out/a4; B=$D/build; mkdir -p "$L" "$B"
CAPD=${CAPD_PREFIX:-$HOME/.local}
exec > >(tee "$L/a4_run.log") 2>&1; TEE=$!
sha256sum $D/a4_cone.py $D/a4_wss.cpp $D/a3_block.py $D/nr_cells.py d_statement/tucker_cone.py $D/run_a4.sh tucker_data/ResultFile
g++ --version | head -1
python3 -I -c 'import sys, mpmath, sympy; print("python", sys.version.split()[0], "mpmath", mpmath.__version__, "sympy", sympy.__version__)'
g++ -I"$CAPD/include" -std=c++17 -O2 -frounding-math -D__USE_FILIB__ -DFILIB_EXTENDED -DFILIB_HAVE_SSE \
  -o "$B/a4_wss" "$D/a4_wss.cpp" -L"$CAPD/lib" -lcapd -lfilib || exit 3
ok=1
python3 -I $D/a4_cone.py 1/100 1/2 4 > "$L/a4_cone.log" 2>&1; cat "$L/a4_cone.log"
tail -n 1 "$L/a4_cone.log" | grep -q "^RESULT: CERTIFIED" || ok=0
for E in main alt; do
  "$B/a4_wss" $E 100 200 8 0.34 27 1541 > "$L/a4_wss_$E.log" 2>&1; r=$?; cat "$L/a4_wss_$E.log"
  { [ $r = 0 ] && tail -n 1 "$L/a4_wss_$E.log" | grep -q "^RESULT: CERTIFIED"; } || ok=0
  # control: the true orbit through the face centre reaches z ~ 7.24 before V > 1541, so z < 7 must fail
  "$B/a4_wss" $E 100 200 8 0.34 7 1541 > "$L/a4_wss_${E}_ctrl_z7.log" 2>&1; r=$?; tail -n 4 "$L/a4_wss_${E}_ctrl_z7.log"
  { [ $r = 1 ] && tail -n 1 "$L/a4_wss_${E}_ctrl_z7.log" | grep -q "^RESULT: NOT CERTIFIED"; } || { echo "control z<7 UNEXPECTED PASS ($E)"; ok=0; }
done
echo "elapsed $SECONDS s"
if [ $ok = 1 ]; then echo "ALL AS EXPECTED"; else echo "NOT AS EXPECTED"; fi
exec 1>&- 2>&-; wait $TEE
[ $ok = 1 ]
