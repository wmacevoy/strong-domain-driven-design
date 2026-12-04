#include <algorithm>
#include <cstdint>
#include <vector>

#include "./max.h"
#include "./no_data_exception.h"

namespace Strong {
  namespace Stats {
    CLAIM(max_is_largest) {
      for (uint32_t a : all<uint32_t>()) {
	for (uint32_t b : all<uint32_t>()) {
	  HOLDS(max(a,b) >= a);
	  HOLDS(max(a,b) >= b);
	  HOLDS(max(a,b) == a || max(a,b) == b);
	}
      }
    }

    CLAIM(max_of_many_is_largest) {
      for (const std::vector<uint32_t> &x : all<std::vector<uint32_t>>()) {
	try {
	  const uint32_t found = max(x);
	  HOLDS(!x.empty());
	  HOLDS(std::find(x.begin(), x.end(), found) != x.end());
	  for (const uint32_t v : x) {
	    HOLDS(found >= v);
	  }
	} catch (const NoDataException &e) {
	  HOLDS(x.empty());
	}
      }
    }
  }
}
