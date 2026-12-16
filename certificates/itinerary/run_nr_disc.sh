#!/bin/bash
# Copyright (c) 2026 XTT. Released under Apache 2.0 license as described in the file LICENSE.
# N_R is a closed disc: nr_disc.py on Tucker's ResultFile (tucker_data/ResultFile, installed by fetch_tucker.sh).
# Run from certificates/:  bash itinerary/run_nr_disc.sh      summary: itinerary/out/run_nr_disc.log
# Exit status: that of nr_disc.py (0 iff RESULT CERTIFIED).
set -u
cd "$(dirname "$0")/.." || exit 2
D=itinerary; mkdir -p $D/out
exec > >(tee $D/out/run_nr_disc.log) 2>&1; TEE=$!
sha256sum $D/nr_disc.py $D/run_nr_disc.sh tucker_data/ResultFile
python3 -I -c 'import sys; print("python", sys.version.split()[0])'
python3 -I $D/nr_disc.py tucker_data/ResultFile; r=$?
echo "elapsed $SECONDS s"
exec 1>&- 2>&-; wait $TEE; exit $r
