#!/bin/bash
# Copyright (c) 2026 XTT. Released under Apache 2.0 license as described in the file LICENSE.
# (A1): a1_cert.py on centre_curve.txt, with its controls. It writes the constants L_r to h0/out/L_r.txt, which must be
# byte-identical to the published h0/L_r.txt.  Run from certificates/, after fetch_tucker.sh:  bash h0/run_a1.sh
# Log: h0/out/a1_cert.log.  Exit 0 iff a1_cert.py exits 0 and the two files are identical.
set -u
cd "$(dirname "$0")/.." || exit 2
D=h0; L=$D/out; mkdir -p "$L"
exec > >(tee "$L/a1_cert.log") 2>&1; TEE=$!
sha256sum $D/a1_cert.py $D/centre_curve.py $D/nr_cells.py d_statement/tucker_cone.py $D/centre_curve.txt $D/run_a1.sh tucker_data/ResultFile
python3 -I -c 'import sys, mpmath; print("python", sys.version.split()[0], "mpmath", mpmath.__version__)'
python3 -I $D/a1_cert.py $D/centre_curve.txt "$L/L_r.txt"; r=$?
echo "exit $r"
sha256sum "$L/L_r.txt" $D/L_r.txt
cmp -s "$L/L_r.txt" $D/L_r.txt; c=$?
echo "out/L_r.txt identical to L_r.txt: $([ $c = 0 ] && echo yes || echo NO)"
echo "elapsed $SECONDS s"
exec 1>&- 2>&-; wait $TEE
[ $r = 0 ] && [ $c = 0 ]
