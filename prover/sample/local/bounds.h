/*
  prover sample: a local value of a class, changed by its own methods (since 2026-12-04).

  Bounds keeps the least and the greatest of the numbers it is given, and expects to have been
  given one before either is asked (pre). larger makes a Bounds as a local, gives it both numbers
  by add, and asks for the greatest: the local becomes what each call leaves it, and what greatest
  expects of its caller is owed here, where it is asked, and kept, since two were given.
*/
#pragma once
#include <cstdint>

#ifndef __cpp_contracts
#define pre( condition )
#endif

class Bounds
{
public:
  Bounds() noexcept : given( false ), lo( 0 ), hi( 0 ) {}

  void add( uint32_t x ) noexcept
  {
    if ( !given || x < lo ) lo = x;
    if ( !given || x > hi ) hi = x;
    given = true;
  }

  uint32_t least() const pre( given ) { return lo; }

  uint32_t greatest() const pre( given ) { return hi; }

  bool invariant() const { return ( given && lo <= hi ) || ( !given && lo == 0 && hi == 0 ); }

private:
  bool given;
  uint32_t lo;
  uint32_t hi;
};

inline uint32_t larger( uint32_t a, uint32_t b ) noexcept
{
  Bounds bounds;
  bounds.add( a );
  bounds.add( b );
  return bounds.greatest();
}
