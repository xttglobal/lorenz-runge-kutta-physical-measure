#!/bin/bash
# Copyright (c) 2026 XTT. Released under Apache 2.0 license as described in the file LICENSE.
# (A2) window certificate: build a2_c0map and a2_c1map for one engine, run a2_window.py;
# log to ../out/a2_window_<engine>.log.
# usage: run_a2_window.sh main|alt [nsplit] [tsrc]   exit 0 iff the last log line is CERTIFIED (box tests pass, control fails)
#   tsrc = main|alt: which itinerary CAPD log (of record) encloses t^- (default main; the log name gets _t<tsrc> when alt)
set -u
E=${1:-main}; NS=${2:-4}; TS=${3:-main}
case "$TS" in main|alt) ;; *) echo "tsrc must be main|alt"; exit 2 ;; esac
case "$E" in main|alt) ;; *) echo "usage: run_a2_window.sh main|alt [nsplit]"; exit 2 ;; esac
D=$(cd "$(dirname "$0")" && pwd); B=$D/build/$E; L=$D/../out; mkdir -p "$B" "$L"
TLOG=$D/../../itinerary/logs/capd_$TS.log
LOG=$L/a2_window_$E.log; [ "$TS" = alt ] && LOG=$L/a2_window_${E}_talt.log
{
echo "host $(uname -n)  date $(date -Is)  engine $E  nsplit $NS  t^- from capd_$TS.log"
sha256sum "$D"/a2_c0map.cpp "$D"/a2_c1map.cpp "$D"/a2_bulk.py "$D"/a2_window.py "$D"/run_a2_window.sh \
  "$D"/../centre_curve.txt "$D"/../L_r.txt "$D"/../../d_statement/tucker_cone.py \
  "$D"/../../tucker_data/ResultFile "$TLOG"
/usr/bin/g++ --version | head -1
for P in a2_c0map a2_c1map; do
  /usr/bin/g++ -I"${CAPD_PREFIX:-$HOME/.local}/include" -std=c++17 -O2 -frounding-math -D__USE_FILIB__ -DFILIB_EXTENDED -DFILIB_HAVE_SSE \
    -o "$B/$P.window" "$D/$P.cpp" -L"${CAPD_PREFIX:-$HOME/.local}/lib" -lcapd -lfilib || exit 3
  mv -f "$B/$P.window" "$B/$P"
done
A2_TMINUS_LOG="$TLOG" python3 -I "$D/a2_window.py" "$E" "$NS"
echo "exit $?  date $(date -Is)"
} > "$LOG" 2>&1
tail -2 "$LOG" | grep -q '^CERTIFIED$'
