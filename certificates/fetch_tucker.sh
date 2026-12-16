#!/bin/bash
# Copyright (c) 2026 XTT. Released under Apache 2.0 license as described in the file LICENSE.
# Download Tucker's data file ResultFile (not redistributed here) to tucker_data/ResultFile, where the programs
# expect it, and verify its SHA-256.
# usage: bash fetch_tucker.sh [existing-copy]     with an argument, that local copy is verified and copied instead
set -eu
D=$(cd "$(dirname "$0")" && pwd)
URL=https://pi.math.cornell.edu/~warwick/main/rodes/ResultFile
SHA=1761265eb566d74cf1118af426538d57c5389011ca73b635f956d13ceea50046
mkdir -p "$D/tucker_data"
T=$(mktemp "$D/tucker_data/.ResultFile.XXXXXX")
trap 'rm -f "$T"' EXIT
if [ $# -ge 1 ]; then
  cp "$1" "$T"
else
  curl -fsSL -o "$T" "$URL"
fi
H=$(sha256sum "$T" | cut -d' ' -f1)
if [ "$H" != "$SHA" ]; then
  echo "ResultFile: sha256 $H, expected $SHA" >&2
  exit 1
fi
chmod 644 "$T"; mv -f "$T" "$D/tucker_data/ResultFile"
trap - EXIT
echo "tucker_data/ResultFile: sha256 $H (as expected), $(wc -l < "$D/tucker_data/ResultFile") lines"
