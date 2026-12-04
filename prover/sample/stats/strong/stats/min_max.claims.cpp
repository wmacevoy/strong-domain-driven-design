#include <cstdint>

#include "./min_max.h"
#include "./min.h"
#include "./max.h"

namespace Strong {
  namespace Stats {

    CLAIM(min_max_construct) {
      const MinMax me;
      HOLDS(!me.ok());
    }

    CLAIM(min_max_least) {
      for (const MinMax me : all<MinMax>()) {
	try {
	  [[maybe_unused]] const uint32_t least = me.least();
	  HOLDS(me.ok() == true);
	} catch (const NoDataException &e) {
	  HOLDS(me.ok() == false);
	}
      }
    }

    CLAIM(min_max_most) {
      for (const MinMax me : all<MinMax>()) {
	try {
	  [[maybe_unused]] const uint32_t most = me.most();
	  HOLDS(me.ok() == true);
	} catch (const NoDataException &e) {
	  HOLDS(me.ok() == false);
	}
      }
    }

    CLAIM(min_max_add) {
      for (const MinMax me : all<MinMax>()) {
	for (const uint32_t x : all<uint32_t>()) {
	  MinMax change(me);
	  change.add(x);
	  const MinMax changed(change);

	  HOLDS(changed.ok());
	  if (me.ok()) {
	    HOLDS(min(me.least(),x) == changed.least());
	    HOLDS(max(me.most(),x) == changed.most());
	  } else {
	    HOLDS(x == changed.least());
	    HOLDS(x == changed.most());
	  }
	}
      }
    }

    /* Every MinMax there can be is made by add alone: one given nothing is a new one, and any
       other is a new one given its least and then its most. "There is a way to make it by add" is
       said by naming the way. */
    CLAIM(min_max_made_by_add) {
      for (const MinMax me : all<MinMax>()) {
	MinMax made;
	if (me.ok()) {
	  made.add(me.least());
	  made.add(me.most());
	}
	HOLDS(made.ok() == me.ok());
	if (me.ok()) {
	  HOLDS(made.least() == me.least() && made.most() == me.most());
	}
      }
    }

  }
}
