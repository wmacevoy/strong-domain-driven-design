/*
  prover sample: bytes given as a pointer and a length, the way ordinary C++ gives them, and as a
  window (subarray.h), the way a domain's ABI takes them (REQUIREMENTS_v5 SHAPE-4).

  frame_begins is a function that is not a method, over `const char*`, whose bytes are signed: it
  reads them through a `const unsigned char*` made from it, as such code does; it is read where it
  stands (from/frame_begins: `stands`), so its raw pointer is said, not refused. Checksum is a class
  whose method takes a window of bytes and reads each one. What is owed is that no byte at or past
  the length, or the window's size, is read.
*/
#include "wire/not-here.h"
#include <cstddef>
#include <cstdint>

#include "strong/subarray.h"

namespace Wire {

/* True if these bytes begin a frame: its mark, a version of 2 or less, and a body that fits. */
inline bool frame_begins( const char* data, size_t n ) noexcept
{
  const unsigned char* p = reinterpret_cast<const unsigned char*>( data );
  if ( n < 4 || p[0] != 0xF7 || p[1] > 2 ) {
    return false;
  }
  const size_t body = ( static_cast<size_t>( p[2] ) << 8 ) | p[3];
  return body <= n - 4;
}

class Checksum
{
private:
  uint32_t sum;
  uint64_t bytes;

public:
  Checksum() noexcept : sum( 0 ), bytes( 0 ) {}

  void add( Strong::subarray<const unsigned char*> data ) noexcept
  {
    for ( uint64_t i = 0; i < data.size(); i++ ) {
      sum += data.at( i );
    }
    bytes += data.size();
  }

  uint32_t get( void ) const noexcept { return sum; }

  bool invariant() const { return true; }
};

}
