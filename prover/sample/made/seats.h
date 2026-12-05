/*
  prover sample: a class whose invariant counts, by the standard library's std::count. A seat is
  taken once; `taken` is how many are, and the invariant says so, of the 16; and none is taken at
  or past `used`, one past the highest taken. So `taken <= used`, which `full`'s assert rests on:
  it is owed never to end the process, and is proved not to, from the counts. A count is had, in
  the invariant, only where the range is within the array: `used <= 16 &&` before it says so.
*/
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstring>

class Seats
{
  uint8_t sat[16]; /* 1 where the seat is taken */
  uint32_t used;   /* one past the highest seat taken */
  uint32_t taken;  /* how many are taken */

public:
  Seats() noexcept : sat(), used( 0 ), taken( 0 ) {}

  /* Seat `at` is taken: false, and nothing changed, if there is no such seat or it is taken. */
  bool take( uint32_t at ) noexcept
  {
    if ( at >= 16 || sat[at] == 1 ) {
      return false;
    }
    sat[at] = 1;
    taken++;
    if ( used < at + 1 ) {
      used = at + 1;
    }
    return true;
  }

  /* Whether every seat is taken. */
  bool full() const noexcept
  {
    assert( taken <= used );
    return taken == 16;
  }

  /* Every seat is free. */
  void clear() noexcept
  {
    memset( sat, 0, sizeof( sat ) );
    used = 0;
    taken = 0;
  }

  bool invariant() const
  {
    return used <= 16 && taken == std::count( sat, sat + 16, 1 ) && std::count( sat + used, sat + 16, 1 ) == 0;
  }
};
