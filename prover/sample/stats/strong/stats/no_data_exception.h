#pragma once

#include <exception>

namespace Strong {
  namespace Stats {
    /* Thrown for asking the least or the most of a MinMax given nothing. It allocates nothing, so
       making it cannot throw. */
    class NoDataException : public std::exception {
    public: NoDataException() noexcept {}
    public: const char *what() const noexcept override { return "no data"; }
    };
  }
}
