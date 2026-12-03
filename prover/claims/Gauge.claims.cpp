/*
  What is claimed of Gauge (model/Gauge.hpp), as a test that cannot be run: model/forall.h says
  how it is read. The prover makes of it the statements in gen/GaugeClaimsOwed.lean, and
  proofs/GaugeClaimsProof.lean proves them. So to know what is proved of Gauge, read this.
*/
#include <cstdint>

#include "Gauge.hpp"
#include "forall.h"

/* Whatever limit it is given, and then whatever level, the level is never above the limit:
   what is set is what is there if it fits, and the limit if it does not. */
CLAIM( a_gauge_is_never_above_its_limit )
{
  Gauge gauge;
  for ( uint32_t limit : all<uint32_t>() ) {
    gauge.setLimit( limit );
    HOLDS( gauge.getLimit() == limit );

    for ( uint32_t value : all<uint32_t>() ) {
      gauge.set( value );
      HOLDS( gauge.get() <= limit );
      HOLDS( gauge.get() == ( value <= limit ? value : limit ) );
      HOLDS( gauge.getLimit() == limit ); /* (setting the level leaves the limit: the next round rests on it) */
    }
  }
}

/* Lowering the limit lowers a level that was above it, and leaves one that was not. */
CLAIM( lowering_the_limit_brings_the_level_down_with_it )
{
  for ( uint32_t limit : all<uint32_t>() ) {
    for ( uint32_t value : all<uint32_t>() ) {
      for ( uint32_t lower : all<uint32_t>() ) {
        Gauge gauge;
        gauge.setLimit( limit );
        gauge.set( value );
        gauge.setLimit( lower );
        HOLDS( gauge.getLimit() == lower );
        HOLDS( gauge.get() <= lower );
        HOLDS( gauge.get() == ( value <= limit ? ( value <= lower ? value : lower ) : ( limit <= lower ? limit : lower ) ) );
      }
    }
  }
}

/* A level set again to what it is stays what it is; and under a limit of at most 1000 it is at
   most 1000. (What a method gives may be handed to a method; and a round of the loop inside is a
   round of the loop around it, so what that one says of `limit` holds here.) */
CLAIM( a_level_under_a_small_limit_is_small_and_set_to_itself_is_unchanged )
{
  for ( uint32_t limit : all<uint32_t>( 0, 1000 ) ) {
    for ( uint32_t value : all<uint32_t>() ) {
      Gauge gauge;
      gauge.setLimit( limit );
      gauge.set( value );
      gauge.set( gauge.get() );
      HOLDS( gauge.get() == ( value <= limit ? value : limit ) );
      HOLDS( gauge.get() <= 1000 );
    }
  }
}
