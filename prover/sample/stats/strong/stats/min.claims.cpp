#include <algorithm>
#include <cstdint>
#include <vector>

#include "./min.h"
#include "./no_data_exception.h"

namespace Strong {
  namespace Stats {
    CLAIM(min_is_smallest) {
      for (uint32_t a : all<uint32_t>()) {
	for (uint32_t b : all<uint32_t>()) {
	  HOLDS(min(a,b) <= a);
	  HOLDS(min(a,b) <= b);
	  HOLDS(min(a,b) == a || min(a,b) == b);
	}
      }
    }

    CLAIM(min_of_many_is_smallest) {
      for (const std::vector<uint32_t> &x : all<std::vector<uint32_t>>()) {
	try {
	  const uint32_t found = min(x);
	  HOLDS(!x.empty());
	  HOLDS(std::find(x.begin(), x.end(), found) != x.end());
	  for (const uint32_t v : x) {
	    HOLDS(found <= v);
	  }
	} catch (const NoDataException &e) {
	  HOLDS(x.empty());
	}
      }
    }
  }
}
