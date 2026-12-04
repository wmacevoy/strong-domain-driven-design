/* Copyright 2026 Warren D. MacEvoy. MIT (strong-domains, LICENSE): one of what the prover trusts, prover/trusted/. */

/*
 * A number that is within its bounds, as a type.
 *
 * bounded<a, b, type> is a `type` from a to b, both included (so that a whole type can be said:
 * bounded<0, UINT64_MAX, uint64_t>). Nothing is tested when one is made or used. Making one from
 * a number is what expects something, of whoever makes it: pre( a <= raw && raw <= b ). After that
 * every use has, for nothing, that the number is within the bounds.
 *
 * "Expects" is C++26's contract. It is proved, not tested (prover/proofs/bounded_ofProof.lean):
 * of this class once, for every type whose values compare by <= and every a and b; and of each
 * class that makes one, that it gives the constructor what it expects. A compiler that knows
 * contracts (g++ 16, -fcontracts) tests it too, and ends the program if it is not so; for any
 * other, `pre` is nothing here, and nothing is tested.
 *
 * For a floating type, a number within finite bounds is not an infinity and is not "not a number":
 * the compiler is asked that the bounds themselves are finite. (A floating bound needs C++20.)
 *
 * Two ways to make one (REQUIREMENTS_v5 SHAPE-4). The constructor, for proved code: nothing tested.
 * bounded_of::checked( raw ), for everything else: it tests what the constructor expects, and
 * throws out_of_bounds where it is not so. Code that is not proved may not call the constructor
 * itself, which expects something of its caller: the proving refuses the program (prover/ingress.py).
 */

#ifndef STRONG_BOUNDED_H
#define STRONG_BOUNDED_H

#include "throws.h"

#ifndef __cpp_contracts
#define pre( condition )
#define STRONG_PRE_IS_NOTHING
#endif

namespace Strong {

/* What bounded_of::checked throws: a number that is not within the bounds. It allocates nothing. */
class out_of_bounds : public std::exception
{
public:
  out_of_bounds() noexcept {}
  const char* what() const noexcept override { return "a number that is not within its bounds"; }
};

template <typename T, T A, T B>
class bounded_of
{
  static_assert( A - A == 0 && B - B == 0, "a bound that is not a finite number" );

private:
  T value;

public:
  explicit bounded_of( T raw ) pre( A <= raw && raw <= B ) : value( raw ) {}

  /* The way in from code that is not proved: one made from raw, or out_of_bounds if raw is not within the bounds. */
  static bounded_of checked( T raw ) THROWS( out_of_bounds )
  {
    if ( !( A <= raw && raw <= B ) ) {
      throw out_of_bounds();
    }
    return bounded_of( raw );
  }

  T number( void ) const noexcept { return value; }

  bool invariant() const { return A <= value && value <= B; }
};

/* The same, as it is said: the bounds first. A bound that the type cannot hold exactly does not compile. */
template <auto A, auto B, typename T> using bounded = bounded_of<T, T{ A }, T{ B }>;

}

#ifdef STRONG_PRE_IS_NOTHING
#undef pre
#undef STRONG_PRE_IS_NOTHING
#endif

#endif
