import LatchOwed

/-! The proofs about Latch: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `Latch.Owed`, generated from the class. Each statement was tried by one
automatic proof; a statement it did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace Latch
namespace Claims

theorem new_safe : Latch.new.isSome := by
  intros; simp_all [Latch.Inv, Latch.raw, Latch.new, Latch.see, Latch.mark, Latch.saw, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : Latch), Latch.new = some me → Latch.Inv me := by
  intros; simp_all [Latch.Inv, Latch.raw, Latch.new, Latch.see, Latch.mark, Latch.saw, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem see_safe : ∀ (me : Latch) («at» : BitVec 32), Latch.Inv me → (Latch.see me «at»).isSome := by
  intros; simp_all [Latch.Inv, Latch.raw, Latch.new, Latch.see, Latch.mark, Latch.saw, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem see_inv : ∀ (me : Latch) («at» : BitVec 32) (me' : Latch) (r : Prooc.Outcome (Unit)), Latch.Inv me → Latch.see me «at» = some (me', r) → r ≠ Prooc.Outcome.ended → Latch.Inv me' := by
  intros; simp_all [Latch.Inv, Latch.raw, Latch.new, Latch.see, Latch.mark, Latch.saw, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem mark_safe : ∀ (me : Latch) («at» : BitVec 32), Latch.Inv me → (Latch.mark me «at»).isSome := by
  intros; simp_all [Latch.Inv, Latch.raw, Latch.new, Latch.see, Latch.mark, Latch.saw, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem mark_inv : ∀ (me : Latch) («at» : BitVec 32) (me' : Latch) (r : Prooc.Outcome (Unit)), Latch.Inv me → Latch.mark me «at» = some (me', r) → r ≠ Prooc.Outcome.ended → Latch.Inv me' := by
  intros; simp_all [Latch.Inv, Latch.raw, Latch.new, Latch.see, Latch.mark, Latch.saw, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem mark_never_ends : ∀ (me : Latch) («at» : BitVec 32) (me' : Latch) (r : Prooc.Outcome (Unit)), Latch.Inv me → Latch.mark me «at» = some (me', r) → r ≠ Prooc.Outcome.ended := by
  intros; simp_all [Latch.Inv, Latch.raw, Latch.new, Latch.see, Latch.mark, Latch.saw, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem saw_safe : ∀ (me : Latch) («at» : BitVec 32), Latch.Inv me → (Latch.saw me «at»).isSome := by
  intros; simp_all [Latch.Inv, Latch.raw, Latch.new, Latch.see, Latch.mark, Latch.saw, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem saw_same : ∀ (me : Latch) («at» : BitVec 32) (me' : Latch) (r : BitVec 8), Latch.saw me «at» = some (me', r) → me' = me := by
  intros; simp_all [Latch.Inv, Latch.raw, Latch.new, Latch.see, Latch.mark, Latch.saw, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : Latch.Owed :=
  { new_safe, new_inv, see_safe, see_inv, mark_safe, mark_inv, mark_never_ends, saw_safe, saw_same }

end Claims
end Latch
