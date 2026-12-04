/* PLAY ONLY: all<MinMax> at small bounds, as the reachable states: what the ABI makes from
   nothing, by up to three adds of a few edge values. Never every pair of fields. */
#pragma once
#include <vector>
#include "strong/stats/min_max.h"

/* PLAY ONLY: all<std::vector<uint32_t>> at small bounds: every vector of up to three edge values. */
template <>
class all<std::vector<uint32_t>>
{
public:
  all() {
    const uint32_t edge[] = { 0u, 1u, 2u, 0x7fffffffu, ~0u - 1u, ~0u };
    std::vector<std::vector<uint32_t>> layer{ {} };
    vectors = layer;
    for (int length = 0; length < 3; ++length) {
      std::vector<std::vector<uint32_t>> next;
      for (const std::vector<uint32_t> &v : layer)
        for (const uint32_t x : edge) { std::vector<uint32_t> w(v); w.push_back(x); next.push_back(w); }
      vectors.insert(vectors.end(), next.begin(), next.end());
      layer = next;
    }
  }
  std::vector<std::vector<uint32_t>>::const_iterator begin() const { return vectors.begin(); }
  std::vector<std::vector<uint32_t>>::const_iterator end() const { return vectors.end(); }
private:
  std::vector<std::vector<uint32_t>> vectors;
};

template <>
class all<Strong::Stats::MinMax>
{
public:
  all() {
    const uint32_t edge[] = { 0u, 1u, 2u, 0x7fffffffu, ~0u - 1u, ~0u };
    std::vector<Strong::Stats::MinMax> layer{ Strong::Stats::MinMax() };
    states = layer;
    for (int depth = 0; depth < 3; ++depth) {
      std::vector<Strong::Stats::MinMax> next;
      for (const Strong::Stats::MinMax &m : layer)
        for (const uint32_t x : edge) { Strong::Stats::MinMax n(m); n.add(x); next.push_back(n); }
      states.insert(states.end(), next.begin(), next.end());
      layer = next;
    }
    for (const uint32_t x : edge) states.push_back(Strong::Stats::MinMax(x));
  }
  std::vector<Strong::Stats::MinMax>::const_iterator begin() const { return states.begin(); }
  std::vector<Strong::Stats::MinMax>::const_iterator end() const { return states.end(); }
private:
  std::vector<Strong::Stats::MinMax> states;
};
