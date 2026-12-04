#!/bin/sh
# The whole check of the prover at a commit, in a copy of its own, so that this checkout may be
# worked on while it runs, and what is checked is that commit and nothing else (the owner,
# 2026-11-29: "stop running SDDD on the working tree"), as gosh's tools/check-at.sh does for gosh:
#
#     tools/check-at.sh [--lite] [COMMIT]     (HEAD if not given)
#
# --lite: the prover's own tests (the judge and the suite), not gosh's proofs. A prover change is
# built on the small tools and tried on gosh when that is worth it, as when gosh is about to take it
# (the owner, 2026-12-04: "use your judgement about when to check with gosh").
#
# The copy is build/at/COMMIT: a clone sharing this checkout's objects, at that commit. What this
# machine runs the check with and fetched once is linked, not fetched again: Lean (.tools) and the
# Python with libclang (.pixi). gosh is read from the checkout beside this one ($GOSH, as
# tools/check.sh reads it). Prints "check-at COMMIT: PASS" and exits 0, or says it failed, with its
# log, and exits 1.
set -eu
cd "$(dirname "$0")/.."
HERE=$(pwd)
lite=""
[ "${1:-}" != --lite ] || { lite=--lite; shift; }
c=$(git rev-parse --verify -q "${1:-HEAD}^{commit}") || { echo "check-at: ${1:-HEAD} is not a commit here"; exit 2; }
at=$HERE/build/at/$c
rm -rf "$at" && mkdir -p "$HERE/build/at"
git clone -q --shared --no-checkout "$HERE" "$at"
git -C "$at" checkout -q --detach "$c"
ln -s "$HERE/.tools" "$at/.tools"
ln -s "$HERE/.pixi" "$at/.pixi"
log=$HERE/build/at/$c.log
if GOSH=${GOSH:-$HERE/../gosh} "$at/tools/check.sh" $lite > "$log" 2>&1; then
    echo "check-at $c: PASS${lite:+ (lite: gosh not proved)} (log: $log)"
else
    tail -n 20 "$log"
    echo "check-at $c: FAIL (log: $log)"
    exit 1
fi
