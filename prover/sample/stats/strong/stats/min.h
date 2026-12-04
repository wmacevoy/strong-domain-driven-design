#pragma once

#include <cstdint>
#include <vector>

#include "../throws.h"
#include "./no_data_exception.h"

namespace Strong {
  namespace Stats {
    uint32_t min(uint32_t a, uint32_t b) noexcept;

    uint32_t min(const std::vector<uint32_t> &x) THROWS(NoDataException);
  }
}
