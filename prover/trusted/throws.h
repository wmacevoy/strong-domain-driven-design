/* Copyright 2026 Warren D. MacEvoy. MIT (strong-domains, LICENSE): one of what the prover trusts, prover/trusted/. */
/*
 * THROWS( E, ... ): what a function may throw, said in its declaration, where noexcept would stand
 * (REQUIREMENTS_v5 SHAPE-4). C++ has no such declaration of its own: its throw( E ) was removed in
 * C++17. So this is a macro. It expands to noexcept( false ), through a check the compiler makes:
 * that each name is a type derived from std::exception, and that there is at least one (a function
 * that throws nothing says noexcept). The prover reads the names from the text (reader.py,
 * throws_said), as it reads pre; what it owes is that nothing else is thrown. When each is thrown
 * is said by the domain's claims.
 *
 *     uint32_t least() const THROWS( NoDataException );
 */
#ifndef STRONG_THROWS_H
#define STRONG_THROWS_H
#include <exception>
#include <type_traits>
namespace Strong {
template <class... E>
constexpr bool throws_listed()
{
  static_assert( sizeof...( E ) > 0, "THROWS() names nothing: write noexcept" );
  static_assert( ( std::is_base_of<std::exception, E>::value && ... ), "THROWS names a type that is not a std::exception" );
  return false;
}
}
#ifndef THROWS          /* (the prover's prelude says it first, as noexcept( false ), where it reads a class) */
#define THROWS( ... ) noexcept( Strong::throws_listed<__VA_ARGS__>() )
#endif
#endif
