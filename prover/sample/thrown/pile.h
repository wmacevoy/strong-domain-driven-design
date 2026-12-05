/*
  prover sample: a call of a method that may throw (since 2026-12-04).

  Pile::least throws when nothing has been given, and says so: THROWS( std::logic_error ). A caller that calls it
  throws what it throws, nothing being caught: smaller declares nothing, so it is owed that it never
  throws, and it is proved, since two numbers are given first; least_or_throw may give none, so it
  declares the throw (THROWS), and it is proved that it throws only then.
*/
#pragma once
#include <cstdint>
#include <stdexcept>
#include "../../trusted/throws.h"

class Pile
{
public:
  Pile() noexcept : given( false ), lo( 0 ) {}

  void add( uint32_t x ) noexcept
  {
    if ( !given || x < lo ) lo = x;
    given = true;
  }

  uint32_t least() const THROWS( std::logic_error )
  {
    if ( !given ) throw std::logic_error( "asked for the least before any number was given" );
    return lo;
  }

  bool invariant() const { return given || lo == 0; }

private:
  bool given;
  uint32_t lo;
};

inline uint32_t smaller( uint32_t a, uint32_t b ) noexcept
{
  Pile pile;
  pile.add( a );
  pile.add( b );
  return pile.least();
}

inline uint32_t least_or_throw( uint32_t a ) THROWS( std::logic_error )
{
  Pile pile;
  if ( a > 0 ) pile.add( a );
  return pile.least();
}
