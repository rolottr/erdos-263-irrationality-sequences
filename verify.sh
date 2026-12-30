#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

sha256sum --strict -c SHA256SUMS
rev=384a0d0e79b08027ae992a3feda8fa75c794806a
curl --fail --silent --show-error --location --retry 3 \
    "https://raw.githubusercontent.com/google-deepmind/formal-conjectures/$rev/FormalConjectures/ErdosProblems/263.lean" \
    -o "$tmp/263.txt"
python3 checks/audit.py prepare "$tmp"

lean --version
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
    lake exe cache get
fi
rm -rf .lake/build
lake build Jumps
for module in Jumps; do
    echo "Replaying $module"
    lake env leanchecker "$module"
done
lake env lean "$tmp/Alignment.lean"
lake env lean "$tmp/Audit.lean" | tee "$tmp/axioms.txt"
python3 checks/audit.py result "$tmp"

for packet in jumps orbits digits phase window witnesses; do
    echo "Gate-0 $packet"
    cp -R "packets/$packet" "$tmp/$packet"
    (
        cd "$tmp/$packet"
        rm constants.json
        if [[ $packet == phase ]]; then
            g++ -std=c++17 -O2 replay.cpp -o replay
            ./replay < seed.hex | cmp - replay.hex
        fi
        case "$packet" in
            jumps|orbits) python3 verify.py ;;
            witnesses) python3 verify.py --write-constants constants.json ;;
            *) python3 verify.py --write-constants ;;
        esac
        python3 verify.py --self-test
    )
    cmp "$tmp/$packet/constants.json" "packets/$packet/constants.json"
done
sha256sum --strict -c SHA256SUMS --quiet
echo "Verification passed"
