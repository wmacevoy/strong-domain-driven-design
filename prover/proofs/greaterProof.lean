import greaterOwed

/-! The proofs about greater: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `greater.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace greater
namespace Proof

theorem new_safe : greater.new.isSome := by
  intros; simp_all [greater.Inv, greater.raw, greater.new, greater.call, imp_greater.Inv, imp_greater.raw, imp_greater.new, imp_greater.call, Bounds.Inv, Bounds.raw, Bounds.new, Bounds.add, Bounds.least_pre, Bounds.least, Bounds.greatest_pre, Bounds.greatest, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : greater), greater.new = some me → greater.Inv me := by
  intros; simp_all [greater.Inv, greater.raw, greater.new, greater.call, imp_greater.Inv, imp_greater.raw, imp_greater.new, imp_greater.call, Bounds.Inv, Bounds.raw, Bounds.new, Bounds.add, Bounds.least_pre, Bounds.least, Bounds.greatest_pre, Bounds.greatest, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem call_safe : ∀ (me : greater) (a : BitVec 32) (b : BitVec 32), greater.Inv me → (greater.call me a b).isSome := by
  intros; simp_all [greater.Inv, greater.raw, greater.new, greater.call, imp_greater.Inv, imp_greater.raw, imp_greater.new, imp_greater.call, Bounds.Inv, Bounds.raw, Bounds.new, Bounds.add, Bounds.least_pre, Bounds.least, Bounds.greatest_pre, Bounds.greatest, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : greater.Owed :=
  { new_safe, new_inv, call_safe }

end Proof
end greater
