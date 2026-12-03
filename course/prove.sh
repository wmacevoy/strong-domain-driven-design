#!/bin/sh
# course/prove.sh NAME: prove the course's class NAME, whose files stand together in one folder of
# course/: NAME.hpp (the class), NAME.proof.lean (the proof of what is owed), and, if there are,
# NAME.claims.cpp (what is claimed, as a test that cannot be run) and NAME.claims-proof.lean.
# It puts them where the prover looks (build/course/NAME) and runs prover/prove.sh. The tools are
# this project's: tools/lean.sh and pixi install make them (or set LEAN and PYTHON).
set -e
cd "$(dirname "$0")/.."
name=${1:?course/prove.sh NAME: which class}
at=$(dirname "$(find course -name "$name.hpp" | head -n 1)")
[ -f "$at/$name.hpp" ] || { echo "course: no $name.hpp under course/"; exit 2; }
: "${LEAN:=$PWD/.tools/lean-4.36.0-linux/bin/lean}" "${PYTHON:=$PWD/.pixi/envs/default/bin/python}"
export LEAN PYTHON
W=$PWD/build/course/$name
rm -rf "$W/model" "$W/claims" "$W/proofs" && mkdir -p "$W/model" "$W/claims" "$W/proofs"
cp "$at"/*.hpp "$W/model/"
[ ! -f "$at/$name.proof.lean" ] || cp "$at/$name.proof.lean" "$W/proofs/${name}Proof.lean"
[ ! -f "$at/$name.claims.cpp" ] || cp "$at/$name.claims.cpp" "$W/claims/$name.claims.cpp"
[ ! -f "$at/$name.claims-proof.lean" ] || cp "$at/$name.claims-proof.lean" "$W/proofs/${name}ClaimsProof.lean"
DOMAIN=$W prover/prove.sh "$name"
