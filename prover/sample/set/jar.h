/*
  prover sample: a jar of at most 100 beans. With fits (fits.h) it is a set of two domains, and
  claims/Jar.claims.cpp is a claim of the set: it makes two jars and calls the function.
*/
#pragma once
#include <cstdint>

class Jar
{
public:
  Jar() noexcept { beans = 0; }

  /* Beans poured in, as many as there is room for. */
  void add( uint32_t n ) noexcept
  {
    uint32_t room = 100 - beans;
    if ( n > room ) {
      n = room;
    }
    beans = beans + n;
  }

  uint32_t count() const noexcept { return beans; }

  /* How many of n there is room for. */
  uint32_t roomFor( uint32_t n ) const noexcept
  {
    uint32_t room = 100 - beans;
    if ( n > room ) return room;
    return n;
  }

  bool invariant() const { return beans <= 100; }

private:
  uint32_t beans;
};
