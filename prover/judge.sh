#!/bin/sh
# judge.sh: does the prover still write, byte for byte, what it wrote? And do its rules still say
# what they said? It proves every class of the prover's own (model/, sample/), and then nothing
# under gen/ may differ from what is committed. Quick (about two minutes); the full judgment of a
# change is this, then test_prooc.py, then the project's tools/check.sh.
#     LEAN=... PYTHON=... sh prover/judge.sh
set -e
cd "$(dirname "$0")"
: "${LEAN:?set LEAN}" "${PYTHON:?set PYTHON}"
export LEAN PYTHON SUBJECT="$PWD/sample"
mkdir -p build     # (a fresh clone has none: tools/check-at.sh runs here in one)
# (each class after what it uses.) bounded_checked_of and Tank are written by REQUIREMENTS_v4's rule
# (a way in that tests with STRONG_CHECK), read under STRONG_ABI=v4 until the owner says how bounded
# is made by v5's (queue item 48).
fail() { tail -n 5 build/judge.log; echo "judge: FAIL: a class of the prover's own is no longer proved"; exit 1; }
sh prove.sh Gauge Tally Bits Zeros Ration Fuse Frame Stamp Mark Keeper Label Opener Score Board Shelf Percent Dial Histogram Checksum frame_begins bounded_of > build/judge.log 2>&1 || fail
STRONG_ABI=v4 sh prove.sh bounded_checked_of Tank >> build/judge.log 2>&1 || fail
sh prove.sh Inbox Latch fits Jar Water Tray Station Bounds larger Pile smaller least_or_throw imp_greater greater Holder Gather Clerk Meter Seats Digits Envelope >> build/judge.log 2>&1 || fail
changed=$(git status --porcelain -- gen)
[ -z "$changed" ] || { echo "$changed" | head -n 10; echo "judge: FAIL: what is generated differs from what is committed (git diff -- prover/gen)"; exit 1; }
echo "judge: ok: $(grep -c '^PROVED' build/judge.log) proved, and gen/ is as committed"
