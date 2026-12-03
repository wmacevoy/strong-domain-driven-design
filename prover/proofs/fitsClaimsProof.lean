import fitsClaimsOwed

/-! The proofs of what claims/fits.claims.cpp claims, as gen/fitsClaimsOwed.lean states it. Trusted
for nothing: checked against that statement and audited. -/

namespace fitsClaims
namespace Proof

/-- Everything owed. -/
theorem owed : fitsClaims.Owed where
  what_fits_is_at_most_the_room_and_what_there_is_loop2 := by
    intro n room
    simp only [fits.call, fits.raw]
    by_cases h : n > room <;> simp [h] <;> bv_omega

end Proof
end fitsClaims
