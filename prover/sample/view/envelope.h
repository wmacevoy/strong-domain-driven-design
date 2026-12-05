/*
 * A sample: a reader of a head. An envelope is eight bytes, a mark (0xA5), a kind, a length (two
 * bytes, most significant first) and a number (four); `read` tests that there are eight, then reads
 * each. Its proof rests on each read lying below the size the test saw: draft.py's second automatic
 * proof, which splits on the tests and takes each read below them as the byte.
 */
#ifndef SAMPLE_VIEW_ENVELOPE_H
#define SAMPLE_VIEW_ENVELOPE_H

#include <cstdint>

#include "strong/subarray.h"

class Envelope
{
private:
  uint32_t got;    /* 1 if a head was read */
  uint64_t whole;  /* the bytes it was read from */
  uint64_t body;   /* where what follows the head begins: 8, or 0 */
  uint32_t kind;
  uint32_t length;
  uint32_t number;

public:
  Envelope() noexcept : got( 0 ), whole( 0 ), body( 0 ), kind( 0 ), length( 0 ), number( 0 ) {}

  bool invariant( void ) const { return got <= 1 && body <= whole && ( got == 1 || body == 0 ); }

  /* Reads a head from the bytes of DATA: 1, and it kept, if they begin with one; 0 if not. */
  uint32_t read( Strong::subarray<const unsigned char*> data ) noexcept
  {
    const uint64_t n = data.size();
    got = 0;
    whole = n;
    body = 0;
    kind = 0;
    length = 0;
    number = 0;
    if ( n < 8 || data.at( 0 ) != 0xA5 ) {
      return 0;
    }
    kind = data.at( 1 );
    length = ( static_cast<uint32_t>( data.at( 2 ) ) << 8 ) | data.at( 3 );
    number = ( static_cast<uint32_t>( data.at( 4 ) ) << 24 ) | ( static_cast<uint32_t>( data.at( 5 ) ) << 16 )
             | ( static_cast<uint32_t>( data.at( 6 ) ) << 8 ) | data.at( 7 );
    body = 8;
    got = 1;
    return 1;
  }

  uint32_t kind_of( void ) const noexcept { return kind; }
  uint32_t length_of( void ) const noexcept { return length; }
  uint32_t number_of( void ) const noexcept { return number; }
};

#endif
