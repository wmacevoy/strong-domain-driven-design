import JarClaimsOwed

/-! The proofs of what claims/Jar.claims.cpp claims of the set {Jar, fits}, as gen/JarClaimsOwed.lean
states it. Trusted for nothing: checked against that statement and audited. -/

namespace JarClaims
namespace Proof

/-- Everything owed. -/
theorem owed : JarClaims.Owed where
  what_fits_is_what_a_jar_takes_loop1 := by
    intro n
    simp only [Jar.new, Jar.add, Jar.count, Jar.roomFor, fits.call, fits.raw]
    by_cases h : 100#32 < n
    · simp [h]
    · simp [h]

end Proof
end JarClaims
