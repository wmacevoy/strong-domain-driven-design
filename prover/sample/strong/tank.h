/*
  prover sample: a class that takes, and makes, a bounded number.

  Tank::fill takes a Level, a number from 0 to 100, and indexes 101 places by it with no test:
  that it stays inside them is had from the type, which was proved once, of every type and every
  pair of bounds. Tank::fill_number makes a Level from any number; that it is within the bounds is
  owed there, where it is made, and proved of Tank.

  Code that is not proved comes in by fill too, with a Level it makes by Level::checked, which
  tests the number and throws if it is not within the bounds (REQUIREMENTS_v5 SHAPE-4). So Tank
  needs no way in of its own: what it takes is a type that is within its bounds however it was made.
*/
#include "strong/bounded.h"
#include <cstdint>

namespace Strong {

static const uint32_t FULL = 100;

typedef bounded<0, FULL, uint32_t> Level;

class Tank
{
private:
  uint32_t marks[101];
  uint32_t level;

public:
  Tank() noexcept : marks(), level( 0 ) {}

  void fill( Level to ) noexcept
  {
    marks[to.number()] += 1;
    level = to.number();
  }

  void fill_number( uint32_t n ) noexcept
  {
    Level to( n % 101 );
    fill( to );
  }

  uint32_t at( void ) const noexcept { return level; }

  bool invariant() const { return level <= FULL; }
};

}
