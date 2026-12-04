import BoundsOwed

/-! The proofs about Bounds: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `Bounds.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace Bounds
namespace Proof

theorem new_safe : Bounds.new.isSome := by
  intros; simp_all [Bounds.Inv, Bounds.raw, Bounds.new, Bounds.add, Bounds.least_pre, Bounds.least, Bounds.greatest_pre, Bounds.greatest, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : Bounds), Bounds.new = some me → Bounds.Inv me := by
  intros; simp_all [Bounds.Inv, Bounds.raw, Bounds.new, Bounds.add, Bounds.least_pre, Bounds.least, Bounds.greatest_pre, Bounds.greatest, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem add_safe : ∀ (me : Bounds) (x : BitVec 32), Bounds.Inv me → (Bounds.add me x).isSome := by
  intros; simp_all [Bounds.Inv, Bounds.raw, Bounds.new, Bounds.add, Bounds.least_pre, Bounds.least, Bounds.greatest_pre, Bounds.greatest, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem add_inv : ∀ (me : Bounds) (x : BitVec 32) (me' : Bounds) (r : Unit), Bounds.Inv me → Bounds.add me x = some (me', r) → Bounds.Inv me' := by
  intros; simp_all [Bounds.Inv, Bounds.raw, Bounds.new, Bounds.add, Bounds.least_pre, Bounds.least, Bounds.greatest_pre, Bounds.greatest, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem least_safe : ∀ (me : Bounds), Bounds.Inv me → Bounds.least_pre me → (Bounds.least me).isSome := by
  intros; simp_all [Bounds.Inv, Bounds.raw, Bounds.new, Bounds.add, Bounds.least_pre, Bounds.least, Bounds.greatest_pre, Bounds.greatest, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem least_same : ∀ (me : Bounds) (me' : Bounds) (r : BitVec 32), Bounds.least me = some (me', r) → me' = me := by
  intros; simp_all [Bounds.Inv, Bounds.raw, Bounds.new, Bounds.add, Bounds.least_pre, Bounds.least, Bounds.greatest_pre, Bounds.greatest, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem greatest_safe : ∀ (me : Bounds), Bounds.Inv me → Bounds.greatest_pre me → (Bounds.greatest me).isSome := by
  intros; simp_all [Bounds.Inv, Bounds.raw, Bounds.new, Bounds.add, Bounds.least_pre, Bounds.least, Bounds.greatest_pre, Bounds.greatest, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem greatest_same : ∀ (me : Bounds) (me' : Bounds) (r : BitVec 32), Bounds.greatest me = some (me', r) → me' = me := by
  intros; simp_all [Bounds.Inv, Bounds.raw, Bounds.new, Bounds.add, Bounds.least_pre, Bounds.least, Bounds.greatest_pre, Bounds.greatest, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : Bounds.Owed :=
  { new_safe, new_inv, add_safe, add_inv, least_safe, least_same, greatest_safe, greatest_same }

end Proof
end Bounds
