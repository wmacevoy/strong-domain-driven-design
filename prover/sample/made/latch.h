/*
  prover sample: a class read where it stands that ends the process by the standard library's
  assert, from its own file's #include <cassert>, which is carried before the class as the
  standard headers of a file of definitions are. What follows the assert rests on it.
*/
#include <cassert>
#include <cstdint>

class Latch
{
  uint8_t seen[16];
  uint32_t count;

public:
  Latch() : seen(), count( 0 ) {}

  /* Slot `at` is seen; the process ends if there is no such slot. */
  void see( uint32_t at )
  {
    assert( at < 16 );
    seen[at] = 1;
    count++;
  }

  bool saw( uint32_t at ) const { return at < 16 && seen[at] == 1; }
};
