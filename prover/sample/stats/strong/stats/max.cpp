#include <cstdint>
#include <vector>

#include "./max.h"
#include "./min_max.h"

namespace Strong {
  namespace Stats {
    uint32_t max(uint32_t a, uint32_t b) noexcept {
      MinMax minMax(a);
      minMax.add(b);
      return minMax.most();
    }

    uint32_t max(const std::vector<uint32_t> &x) THROWS(NoDataException) {
      MinMax minMax;
      for (const uint32_t v : x) minMax.add(v);
      return minMax.most();
    }
  }
}
