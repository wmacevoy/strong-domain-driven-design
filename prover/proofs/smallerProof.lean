import smallerOwed

/-! The proofs about smaller: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `smaller.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace smaller
namespace Proof

theorem new_safe : smaller.new.isSome := by
  intros; simp_all [smaller.Inv, smaller.raw, smaller.new, smaller.call, Pile.Inv, Pile.raw, Pile.new, Pile.add, Pile.least, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : smaller), smaller.new = some me → smaller.Inv me := by
  intros; simp_all [smaller.Inv, smaller.raw, smaller.new, smaller.call, Pile.Inv, Pile.raw, Pile.new, Pile.add, Pile.least, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem call_safe : ∀ (me : smaller) (a : BitVec 32) (b : BitVec 32), smaller.Inv me → (smaller.call me a b).isSome := by
  intros; simp_all [smaller.Inv, smaller.raw, smaller.new, smaller.call, Pile.Inv, Pile.raw, Pile.new, Pile.add, Pile.least, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem call_never_throws : ∀ (me : smaller) (a : BitVec 32) (b : BitVec 32) (me' : smaller) (r : Prooc.Outcome (BitVec 32)), smaller.Inv me → smaller.call me a b = some (me', r) → r ≠ Prooc.Outcome.thrown := by
  intros; simp_all [smaller.Inv, smaller.raw, smaller.new, smaller.call, Pile.Inv, Pile.raw, Pile.new, Pile.add, Pile.least, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : smaller.Owed :=
  { new_safe, new_inv, call_safe, call_never_throws }

end Proof
end smaller
