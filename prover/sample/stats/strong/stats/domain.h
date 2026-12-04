/*
  Strong::Stats, the owner's hello sample (first written as hi/): MinMax, and min and max of two
  numbers and of many, as REQUIREMENTS_v5 SHAPE-4 shapes a domain. Its ABI takes only primitives,
  standard types and strong values; it has no _checked and no pre; what it may throw is said by
  THROWS (strong/throws.h), and when, by its claims.

  NOT YET PROVED: the prover does not yet read a domain as a directory, a .cpp beside its header,
  all<Class> (the states a class can reach), try and catch or a local in a claim, std::vector, or
  THROWS. Today tools/run.sh builds it, runs its claims at small bounds (play_all.h gives all<MinMax>
  and all<std::vector<uint32_t>> as what can be run), and checks its ABI by a sketch of the lint
  (tools/abi_lint.py). Queue item 48.
*/
#pragma once

#include "./no_data_exception.h"
#include "./min_max.h"
#include "./min.h"
#include "./max.h"
