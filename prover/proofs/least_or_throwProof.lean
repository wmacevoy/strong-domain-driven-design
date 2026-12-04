import least_or_throwOwed

/-! The proofs about least_or_throw: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `least_or_throw.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace least_or_throw
namespace Proof

theorem new_safe : least_or_throw.new.isSome := by
  intros; simp_all [least_or_throw.Inv, least_or_throw.raw, least_or_throw.new, least_or_throw.call, Pile.Inv, Pile.raw, Pile.new, Pile.add, Pile.least, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : least_or_throw), least_or_throw.new = some me → least_or_throw.Inv me := by
  intros; simp_all [least_or_throw.Inv, least_or_throw.raw, least_or_throw.new, least_or_throw.call, Pile.Inv, Pile.raw, Pile.new, Pile.add, Pile.least, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem call_safe : ∀ (me : least_or_throw) (a : BitVec 32), least_or_throw.Inv me → (least_or_throw.call me a).isSome := by
  intros; simp_all [least_or_throw.Inv, least_or_throw.raw, least_or_throw.new, least_or_throw.call, Pile.Inv, Pile.raw, Pile.new, Pile.add, Pile.least, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : least_or_throw.Owed :=
  { new_safe, new_inv, call_safe }

end Proof
end least_or_throw
