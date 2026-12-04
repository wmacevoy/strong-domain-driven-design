#pragma once

#include <exception>
#include <type_traits>

namespace Strong {
  /* What THROWS expands to. It checks that each name is a type derived from std::exception, and
     is false, so the function is noexcept(false). */
  template <class... E> constexpr bool throws_listed() {
    static_assert(sizeof...(E) > 0, "THROWS() names nothing: write noexcept");
    static_assert((std::is_base_of<std::exception, E>::value && ...), "THROWS names a type that is not a std::exception");
    return false;
  }
}

/* THROWS( E, ... ) in place of noexcept: the function may throw these, and only these. The compiler
   checks the names; the lint reads them; the prover owes that nothing else is thrown. When each is
   thrown is said by the domain's claims. */
#define THROWS( ... ) noexcept( Strong::throws_listed<__VA_ARGS__>() )
