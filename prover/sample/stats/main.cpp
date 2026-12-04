#include <iostream>
#include <vector>

#include "strong/stats/domain.h"

int main() {
  std::cout << "weak main: min(3,5)=" << Strong::Stats::min(3,5) << std::endl;
  std::cout << "weak main: max({7,3,12})=" << Strong::Stats::max(std::vector<uint32_t>{7,3,12}) << std::endl;
  try {
    std::cout << Strong::Stats::max(std::vector<uint32_t>{}) << std::endl;
  } catch (const Strong::Stats::NoDataException &e) {
    std::cout << "weak main: max({}) threw: " << e.what() << std::endl;
  }
  return 0;
}
