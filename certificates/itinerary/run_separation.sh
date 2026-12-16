#!/bin/bash
# Copyright (c) 2026 XTT. Released under Apache 2.0 license as described in the file LICENSE.
# separation_check.py on Tucker's ResultFile (tucker_data/ResultFile, installed by fetch_tucker.sh).
# Run from certificates/:  bash itinerary/run_separation.sh      summary: itinerary/out/run_separation.log
# Exit status: that of separation_check.py (0 iff SEPARATION HOLDS).
set -u
cd "$(dirname "$0")/.." || exit 2
D=itinerary; mkdir -p $D/out
exec > >(tee $D/out/run_separation.log) 2>&1; TEE=$!
sha256sum $D/separation_check.py $D/run_separation.sh tucker_data/ResultFile
python3 -I -c 'import sys, mpmath, sympy; print("python", sys.version.split()[0], "mpmath", mpmath.__version__, "sympy", sympy.__version__)'
python3 -I $D/separation_check.py tucker_data/ResultFile; r=$?
echo "elapsed $SECONDS s"
exec 1>&- 2>&-; wait $TEE; exit $r
