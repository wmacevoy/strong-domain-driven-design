import RationOwed

/-! The proofs about Ration: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `Ration.Owed`, generated from the class. Each statement was tried by one
automatic proof; a statement it did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace Ration
namespace Claims

theorem new_safe : Ration.new.isSome := by
  intros; simp_all [Ration.Inv, Ration.raw, Ration.new, Ration.take, Ration.refill, Ration.remaining, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : Ration), Ration.new = some me → Ration.Inv me := by
  intros; simp_all [Ration.Inv, Ration.raw, Ration.new, Ration.take, Ration.refill, Ration.remaining, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem take_safe : ∀ (me : Ration) (n : BitVec 32), Ration.Inv me → (Ration.take me n).isSome := by
  intros; simp_all [Ration.Inv, Ration.raw, Ration.new, Ration.take, Ration.refill, Ration.remaining, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem take_inv : ∀ (me : Ration) (n : BitVec 32) (me' : Ration) (r : Prooc.Outcome (BitVec 32)), Ration.Inv me → Ration.take me n = some (me', r) → r ≠ Prooc.Outcome.ended → Ration.Inv me' := by
  intros; simp_all [Ration.Inv, Ration.raw, Ration.new, Ration.take, Ration.refill, Ration.remaining, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem take_never_ends : ∀ (me : Ration) (n : BitVec 32) (me' : Ration) (r : Prooc.Outcome (BitVec 32)), Ration.Inv me → Ration.take me n = some (me', r) → r ≠ Prooc.Outcome.ended := by
  intros; simp_all [Ration.Inv, Ration.raw, Ration.new, Ration.take, Ration.refill, Ration.remaining, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem refill_safe : ∀ (me : Ration), Ration.Inv me → (Ration.refill me).isSome := by
  intros; simp_all [Ration.Inv, Ration.raw, Ration.new, Ration.take, Ration.refill, Ration.remaining, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem refill_inv : ∀ (me : Ration) (me' : Ration) (r : Prooc.Outcome (Unit)), Ration.Inv me → Ration.refill me = some (me', r) → Ration.Inv me' := by
  intros; simp_all [Ration.Inv, Ration.raw, Ration.new, Ration.take, Ration.refill, Ration.remaining, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem remaining_safe : ∀ (me : Ration), Ration.Inv me → (Ration.remaining me).isSome := by
  intros; simp_all [Ration.Inv, Ration.raw, Ration.new, Ration.take, Ration.refill, Ration.remaining, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem remaining_same : ∀ (me : Ration) (me' : Ration) (r : BitVec 32), Ration.remaining me = some (me', r) → me' = me := by
  intros; simp_all [Ration.Inv, Ration.raw, Ration.new, Ration.take, Ration.refill, Ration.remaining, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : Ration.Owed :=
  { new_safe, new_inv, take_safe, take_inv, take_never_ends, refill_safe, refill_inv, remaining_safe, remaining_same }

end Claims
end Ration
