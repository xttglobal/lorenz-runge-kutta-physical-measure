#!/bin/bash
# Copyright (c) 2026 XTT. Released under Apache 2.0 license as described in the file LICENSE.
# (A2) window wedge containment by descending iteration; exit 0 iff CONTAINED and the 1%-shrunk control is NOT CONTAINED.
D="$(cd "$(dirname "$0")" && pwd)"; L="$D/../out"; mkdir -p "$L"
exec > >(tee "$L/a2_wedge_desc.log") 2>&1
echo "host $(uname -n)  date $(date -Is)"; sha256sum "$D/a2_wedge_desc.py" "$D/a2_window.py" "$D/a2_bulk.py"
mkdir -p "$D/build/main"
/usr/bin/g++ -I"${CAPD_PREFIX:-$HOME/.local}/include" -std=c++17 -O2 -frounding-math -D__USE_FILIB__ -DFILIB_EXTENDED -DFILIB_HAVE_SSE \
  -o "$D/build/main/a2_c0map" "$D/a2_c0map.cpp" -L"${CAPD_PREFIX:-$HOME/.local}/lib" -lcapd -lfilib || exit 3
python3 -I "$D/a2_wedge_desc.py"; r1=$?
echo "--- control: run sigma shrunk by 1% (must be NOT CONTAINED)"
A2_CTRL=1 python3 -I "$D/a2_wedge_desc.py"; r2=$?
if [ $r1 = 0 ] && [ $r2 != 0 ]; then echo "ALL AS EXPECTED"; exit 0; else echo "NOT AS EXPECTED"; exit 1; fi
