#pragma once

#include <cstdint>

#include "../throws.h"
#include "./no_data_exception.h"

namespace Strong {
  namespace Stats {
    class MinMax {
    private: uint32_t _lo;
    private: uint32_t _hi;
    public: MinMax() noexcept : _lo(~0u),_hi(0u) {}
    public: explicit MinMax(uint32_t first) noexcept : _lo(first),_hi(first) {}

    public: void add(uint32_t x) noexcept {
	_lo = x < _lo ? x : _lo;
	_hi = _hi < x ? x : _hi;
      }

    public: uint32_t least() const THROWS(NoDataException) {
	if (!ok()) throw NoDataException();
	return _lo;
      }

    public: uint32_t most() const THROWS(NoDataException) {
	if (!ok()) throw NoDataException();
	return _hi;
      }

    public: bool ok() const noexcept { return _lo <= _hi; }

      /* Given nothing, it is as made; given something, the least is at most the most. */
    public: bool invariant() const noexcept { return _lo <= _hi || (_lo == ~0u && _hi == 0u); }
    };
  }
}
