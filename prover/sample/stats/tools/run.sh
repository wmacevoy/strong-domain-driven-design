#!/bin/sh
# PLAY: build hi, run its claims at small bounds (all<MinMax> from play_all.h), and lint its ABI.
# Run from prover/sample/stats/. Uses the prover's model/forall.h, and the Python of the checkout (.pixi).
set -e
B=${BUILD:-build/hi}; mkdir -p "$B"
F=../../model/forall.h
W="-std=c++17 -Wall -Wextra -Werror -I."
c++ $W main.cpp strong/stats/min.cpp strong/stats/max.cpp -o "$B/main" && "$B/main"
c++ $W -c strong/stats/min.cpp -o "$B/min.o"
c++ $W -c strong/stats/max.cpp -o "$B/max.o"
for f in strong/stats/*.claims.cpp; do
  printf '%s: ' "$f"
  c++ $W -fsanitize=address,undefined -DPROOC_RUN -include "$F" -include play_all.h "$f" "$B/min.o" "$B/max.o" -o "$B/claims"
  "$B/claims"
done
${PYTHON:-../../../.pixi/envs/default/bin/python} -I tools/abi_lint.py "$PWD"
