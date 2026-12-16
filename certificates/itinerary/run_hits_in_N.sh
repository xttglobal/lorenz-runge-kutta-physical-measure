#!/bin/bash
# Copyright (c) 2026 XTT. Released under Apache 2.0 license as described in the file LICENSE.
# Hits of W^u(0)+ in Tucker's N, and N in {xy < 72}: hits_in_N.py on the ResultFile and the three engine logs
# (by default the logs of record in itinerary/logs/; ENGINE_LOGDIR=itinerary/out reads your own engine runs).
# Run from certificates/:  bash itinerary/run_hits_in_N.sh      summary: itinerary/out/run_hits_in_N.log
# Exit status: that of hits_in_N.py (0 iff RESULT CERTIFIED).
set -u
cd "$(dirname "$0")/.." || exit 2
D=itinerary; G=${ENGINE_LOGDIR:-$D/logs}; mkdir -p $D/out
exec > >(tee $D/out/run_hits_in_N.log) 2>&1; TEE=$!
sha256sum $D/hits_in_N.py $D/run_hits_in_N.sh tucker_data/ResultFile "$G/capd_main.log" "$G/capd_alt.log" "$G/arb_main.log"
python3 -I -c 'import sys, mpmath, sympy; print("python", sys.version.split()[0], "mpmath", mpmath.__version__, "sympy", sympy.__version__)'
python3 -I $D/hits_in_N.py tucker_data/ResultFile "$G/capd_main.log" "$G/capd_alt.log" "$G/arb_main.log"; r=$?
echo "elapsed $SECONDS s"
exec 1>&- 2>&-; wait $TEE; exit $r
