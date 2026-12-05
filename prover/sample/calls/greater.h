/*
  prover sample: a function that calls a function of the set, each named by its C++ name (since
  2026-12-04).

  Measure::greater is the boundary: what a caller reasons from. It calls Measure::imp::greater, the
  implementation, which makes a Bounds, gives it both numbers, and asks for the greatest. The two
  have one spelling, so each from/ file names its function with its namespaces; from/greater says
  `uses imp_greater` for the call, and `uses Bounds` for what that function's text is written with.
*/
#pragma once
#include <cstdint>

#include "local/bounds.h"

namespace Measure {

namespace imp {

inline uint32_t greater( uint32_t a, uint32_t b )
{
  Bounds bounds;
  bounds.add( a );
  bounds.add( b );
  return bounds.greatest();
}

}

inline uint32_t greater( uint32_t a, uint32_t b ) noexcept { return imp::greater( a, b ); }

}
