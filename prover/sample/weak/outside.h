/*
  prover sample: code that is not proved, which uses a class that is.

  Nothing here is read by the generator. It may come in to Tank only by what expects nothing of
  its caller: Tank::fill, with a Level made by Level::checked, which tests the number and throws
  if it is not within the bounds. Were it to make a Level by its constructor, nothing would test
  the number and nothing would prove it: ingress.py refuses that.
*/
#include "strong/tank.h"

namespace Strong {

inline bool from_outside( Tank& tank, uint32_t anything )
{
  try {
    tank.fill( Level::checked( anything ) );
  } catch ( const out_of_bounds& ) {
    return false;
  }
  return true;
}

}
