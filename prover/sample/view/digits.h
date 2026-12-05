/*
 * A sample: a method of the class handed a view by another (a pointer and its length), whole, and
 * from a place within it. The digits of a text are read one at a time by `one`, which reads at
 * `at`; `first` hands it the caller's view as it is, and `after` hands it the view less its first
 * byte. What each call hands on is owed to lie within what the caller has.
 */
#ifndef SAMPLE_VIEW_DIGITS_H
#define SAMPLE_VIEW_DIGITS_H

#include <cstdint>

class Digits
{
private:
  uint64_t at;   /* where the next digit is read */
  uint64_t last; /* the digit last read */
  uint32_t got;  /* 1 if the last read found one */

  /* The digit at `at` of the N bytes of TEXT: `got` 1, it in `last` and `at` past it; `got` 0 if
     there is none there. (It gives nothing: a call that changes the object is a statement.) */
  void one( const char* text, uint64_t n )
  {
    const unsigned char* b = reinterpret_cast<const unsigned char*>( text );
    got = 0;
    if ( at >= n ) {
      return;
    }
    const uint64_t c = b[at];
    if ( c < 48 || c > 57 ) {
      return;
    }
    last = c - 48;
    at = at + 1;
    got = 1;
  }

public:
  Digits() noexcept : at( 0 ), last( 0 ), got( 0 ) {}

  bool invariant( void ) const { return last <= 9; }

  /* The first digit of TEXT; 99 if there is none. */
  uint64_t first( const char* text, uint64_t n ) noexcept
  {
    at = 0;
    one( text, n );
    if ( got == 0 ) {
      return 99;
    }
    return last;
  }

  /* The digit after the first byte of TEXT; 99 if there is none. */
  uint64_t after( const char* text, uint64_t n ) noexcept
  {
    if ( n < 1 ) {
      return 99;
    }
    at = 0;
    one( text + 1, n - 1 );
    if ( got == 0 ) {
      return 99;
    }
    return last;
  }
};

#endif
