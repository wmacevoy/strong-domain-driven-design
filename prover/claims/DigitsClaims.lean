import DigitsOwed

/-! The proofs about Digits: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `Digits.Owed`, generated from the class. Each statement was tried by one
automatic proof; a statement it did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace Digits
namespace Claims

theorem new_safe : Digits.new.isSome := by
  intros; simp_all [Digits.Inv, Digits.raw, Digits.new, Digits.one, Digits.first, Digits.after, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : Digits), Digits.new = some me → Digits.Inv me := by
  intros; simp_all [Digits.Inv, Digits.raw, Digits.new, Digits.one, Digits.first, Digits.after, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem first_safe : ∀ (me : Digits) (text : Prooc.Bytes), Digits.Inv me → (Digits.first me text).isSome := by
  intros; simp_all [Digits.Inv, Digits.raw, Digits.new, Digits.one, Digits.first, Digits.after, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem first_inv : ∀ (me : Digits) (text : Prooc.Bytes) (me' : Digits) (r : BitVec 64), Digits.Inv me → Digits.first me text = some (me', r) → Digits.Inv me' := by
  intros; simp_all [Digits.Inv, Digits.raw, Digits.new, Digits.one, Digits.first, Digits.after, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem after_safe : ∀ (me : Digits) (text : Prooc.Bytes), Digits.Inv me → (Digits.after me text).isSome := by
  intros; simp_all [Digits.Inv, Digits.raw, Digits.new, Digits.one, Digits.first, Digits.after, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem after_inv : ∀ (me : Digits) (text : Prooc.Bytes) (me' : Digits) (r : BitVec 64), Digits.Inv me → Digits.after me text = some (me', r) → Digits.Inv me' := by
  intros; simp_all [Digits.Inv, Digits.raw, Digits.new, Digits.one, Digits.first, Digits.after, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : Digits.Owed :=
  { new_safe, new_inv, first_safe, first_inv, after_safe, after_inv }

end Claims
end Digits
