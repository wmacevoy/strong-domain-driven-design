/*
  prover sample: a class read where it stands that ends the process by the standard library's
  assert, from its own file's #include <cassert>, which is carried before the class as the
  standard headers of a file of definitions are. What follows the assert rests on it. An assert
  may end the process only where the class's from/ file declares it: see's is declared (ends see:
  ...); mark's is not, and is owed never to fail, which it cannot, since `at % 16` is below 16.
*/
#include <cassert>
#include <cstdint>

class Latch
{
  uint8_t seen[16];
  uint32_t count;

public:
  Latch() noexcept : seen(), count( 0 ) {}

  /* Slot `at` is seen; the process ends if there is no such slot. */
  void see( uint32_t at ) noexcept
  {
    assert( at < 16 );
    seen[at] = 1;
    count++;
  }

  /* Slot `at`, counted round the 16, is seen. */
  void mark( uint32_t at ) noexcept
  {
    uint32_t i = at % 16;
    assert( i < 16 );
    seen[i] = 1;
    count++;
  }

  bool saw( uint32_t at ) const noexcept { return at < 16 && seen[at] == 1; }
};
