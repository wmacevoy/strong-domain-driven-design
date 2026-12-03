/*
  What is claimed of the set {Jar, fits}, as a test that cannot be run: two objects, and a
  function called in a condition and as an argument. Lean checks a proof of it
  (proofs/JarClaimsProof.lean).
*/
#include <cstdint>

#include "set/fits.h"
#include "set/jar.h"

#include "forall.h"

/* Into two new jars, n beans, and what fits of n: the two hold the same; and what a jar holds
   fits in it. And a new jar has room for what fits in 100. */
CLAIM( what_fits_is_what_a_jar_takes )
{
  for ( uint32_t n : all<uint32_t>() ) {
    Jar a;
    Jar b;
    HOLDS( a.roomFor( n ) == fits( n, 100 ) );
    a.add( n );
    b.add( fits( n, 100 ) );
    HOLDS( a.count() == b.count() );
    HOLDS( fits( a.count(), 100 ) == a.count() );
  }
}
