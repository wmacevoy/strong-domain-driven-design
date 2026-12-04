#!/bin/sh
# The check: the prover's own tests (what it reads, refuses and proves of the classes written for
# them, and the audit refusing claims made to cheat); then gosh's proofs, run by this prover, of gosh
# at the commit tools/gosh.commit names, from the checkout beside this project. Success prints "check: PASS". It refuses to start without what it
# needs (SE1/T2).
#
#     tools/check.sh          everything: what a merge is held to (run it by tools/check-at.sh, at a commit)
#     tools/check.sh --lite   while working: the prover's own tests alone
#
# gosh's proofs stand in gosh, beside its classes, and gosh runs them by its tools/proofs.sh with
# its own copy of the prover (since 2026-11-21). Here the same proofs are run by this prover, so
# that a change to it is seen on gosh before gosh takes it. gosh is read, never changed (a copy of it is built here): what the
# prover writes goes to build/gosh here.
set -e
cd "$(dirname "$0")/.."
MODE=heavy
for a in "$@"; do
    case "$a" in
        --lite) MODE=lite ;;
        *) echo "check: cannot start: $a is not --lite"; exit 2 ;;
    esac
done
LEAN_VERSION=4.36.0
: "${LEAN:=$PWD/.tools/lean-$LEAN_VERSION-linux/bin/lean}" "${PYTHON:=$PWD/.pixi/envs/default/bin/python}" "${GOSH:=$PWD/../gosh}"
export LEAN PYTHON
[ -x "$LEAN" ] || { echo "check: cannot start: no Lean at $LEAN (tools/lean.sh fetches it; or set LEAN)"; exit 2; }
case "$("$LEAN" --version)" in
    *"version $LEAN_VERSION,"*) ;;
    *) echo "check: cannot start: $LEAN is not Lean $LEAN_VERSION, the version pinned"; exit 2 ;;
esac
"$PYTHON" -c 'import clang.cindex' 2>/dev/null || { echo "check: cannot start: $PYTHON has no libclang (pixi install makes one; or set PYTHON)"; exit 2; }

# 1. The prover's own tests: first the judge (what it writes of its own classes is what is committed;
# not run here until 2026-11-29, when it was found failing on main), then the red cases.
mkdir -p build
PATH="$(dirname "$LEAN"):$PATH" sh prover/judge.sh || { echo "check: FAIL: the judge (prover/judge.sh)"; exit 1; }
PATH="$(dirname "$LEAN"):$PATH" "$PYTHON" prover/test_prooc.py > build/prover-tests.log 2>&1 || { tail -n 20 build/prover-tests.log; echo "check: FAIL: the prover's own tests (log: build/prover-tests.log)"; exit 1; }
echo "prover: its own tests pass ($(grep -c . build/prover-tests.log) lines: build/prover-tests.log)"
if [ "$MODE" = lite ]; then
    echo "check: PASS (lite: the prover's own tests; NOT run: gosh's proofs by this prover. The whole check is tools/check.sh)"
    exit 0
fi

# 2. gosh's proofs, by this prover: every domain, the lint of all of gosh, and each broken. Of gosh at
# the commit tools/gosh.commit names, in a copy of its own (build/gosh-at-COMMIT: a clone sharing the
# objects of the checkout at $GOSH, and of its core), built once per commit: so gosh may be worked on
# while this runs, and a result here names the gosh it was had of. A prover change gosh needs moves
# both pins, this one and gosh's tools/prover.commit.
[ -d "$GOSH/.git" ] || { echo "check: cannot start: no checkout of gosh at $GOSH (set GOSH)"; exit 2; }
GOSH_COMMIT=$(cat tools/gosh.commit)
git -C "$GOSH" cat-file -e "$GOSH_COMMIT^{commit}" 2>/dev/null || git -C "$GOSH" fetch -q origin "$GOSH_COMMIT" \
    || { echo "check: cannot start: $GOSH has no commit $GOSH_COMMIT (tools/gosh.commit), and could not fetch it"; exit 2; }
G=$PWD/build/gosh-at-$GOSH_COMMIT
if [ ! -f "$G/.built" ]; then
    rm -rf "$G"
    git clone -q --shared --no-checkout "$GOSH" "$G"
    git -C "$G" checkout -q --detach "$GOSH_COMMIT"
    git clone -q --shared --no-checkout "$GOSH/core" "$G/core.part" && mv "$G/core.part/.git" "$G/core/.git" && rmdir "$G/core.part"
    git -C "$G/core" checkout -q --detach "$(git -C "$G" rev-parse HEAD:core)"
    [ ! -d "$GOSH/.deps" ] || ln -s "$GOSH/.deps" "$G/.deps"     # what the core builds with, where gosh fetched it (tools/deps.sh): the machine's, not a commit's
    # (GOSH unset: gosh's own scripts take it for the gosh they work on, which would be the checkout,
    # not this copy of it)
    (cd "$G" && env -u GOSH tools/build.sh) > build/gosh-build.log 2>&1 || { tail -n 20 build/gosh-build.log; echo "check: FAIL: gosh at $GOSH_COMMIT does not build (log: build/gosh-build.log)"; exit 1; }
    touch "$G/.built"
fi
[ -x "$G/tools/proofs.sh" ] || { echo "check: cannot start: gosh at $GOSH_COMMIT has no tools/proofs.sh"; exit 2; }
# STRONG_ABI=v4: gosh is written by v4's rule (`_checked`, STRONG_CHECK, `throws` in its from files)
# until its domains are written again by v5's (queue item 48, its last batch). So it is proved by
# this prover with v4's trusted files: prover/trusted/ and the trusted domains' proofs (bounded_of,
# bounded_checked_of) as they stand at the prover gosh names, of which gosh keeps exact copies.
V4=$PWD/build/prover-for-gosh-v4
GOSH_PROVER=$(git -C "$G" show HEAD:tools/prover.commit)
rm -rf "$V4" && mkdir -p "$V4" && cp -R prover/. "$V4/" && rm -rf "$V4/trusted" "$V4/gen" "$V4/build"
git archive "$GOSH_PROVER" prover/trusted prover/proofs/bounded_ofProof.lean prover/proofs/bounded_checked_ofProof.lean \
    | tar -x -C "$V4" --strip-components=1 || { echo "check: cannot start: no prover $GOSH_PROVER (gosh's tools/prover.commit) here"; exit 2; }
(cd "$G" && env -u GOSH STRONG_ABI=v4 PROVER=$V4 PROOFS_OUT=$OLDPWD/build/gosh tools/proofs.sh) || { echo "check: FAIL: gosh's proofs (at $GOSH_COMMIT), by this prover"; exit 1; }
echo "check: PASS"
