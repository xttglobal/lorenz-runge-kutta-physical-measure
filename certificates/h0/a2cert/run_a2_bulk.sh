#!/bin/bash
# Copyright (c) 2026 XTT. Released under Apache 2.0 license as described in the file LICENSE.
# (A2) bulk certificate: build a2_c0map for one engine, run a2_bulk.py on X̄_R outside the
# window (28999/10000, 29001/10000); log and per-piece record to ../out/a2_bulk_<engine>.{log,_pieces.txt.gz}.
# usage: run_a2_bulk.sh main|alt [nproc]      exit 0 iff the last log line is CERTIFIED
set -u
E=${1:-main}; NP=${2:-6}
case "$E" in main|alt) ;; *) echo "usage: run_a2_bulk.sh main|alt [nproc]"; exit 2 ;; esac
D=$(cd "$(dirname "$0")" && pwd); B=$D/build/$E; L=$D/../out; mkdir -p "$B" "$L"
LOG=$L/a2_bulk_$E.log
{
echo "host $(uname -n)  date $(date -Is)  engine $E  nproc $NP"
sha256sum "$D"/a2_c0map.cpp "$D"/a2_bulk.py "$D"/run_a2_bulk.sh "$D"/../centre_curve.txt "$D"/../L_r.txt \
  "$D"/../../d_statement/tucker_cone.py "$D"/../../tucker_data/ResultFile
/usr/bin/g++ --version | head -1
/usr/bin/g++ -I"${CAPD_PREFIX:-$HOME/.local}/include" -std=c++17 -O2 -frounding-math -D__USE_FILIB__ -DFILIB_EXTENDED -DFILIB_HAVE_SSE \
  -o "$B/a2_c0map" "$D/a2_c0map.cpp" -L"${CAPD_PREFIX:-$HOME/.local}/lib" -lcapd -lfilib || exit 3
python3 -I "$D/a2_bulk.py" "$E" "$NP" "$L/a2_bulk_$E"
echo "exit $?  date $(date -Is)"
} > "$LOG" 2>&1
grep -q '^CERTIFIED$' "$LOG"
