import SeatsOwed

/-! The proofs about Seats: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `Seats.Owed`, generated from the class. Each statement was tried by one
automatic proof; a statement it did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace Seats
namespace Claims

theorem new_safe : Seats.new.isSome := by
  intros; simp_all [Seats.Inv, Seats.raw, Seats.new, Seats.take, Seats.full, Seats.clear, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, BitVec.toNat_eq, Prooc.counted_mod, Prooc.count_some, Prooc.counted_replicate, Prooc.counted_filled, Prooc.counted_set_in, Prooc.counted_set_out] <;> (try split) <;> (try split at *) <;> grind [Prooc.counted_le, Prooc.counted_le_size, → Prooc.counted_le_of_zero, Prooc.counted_replicate, Prooc.counted_set_in, Prooc.counted_set_out]

theorem new_inv : ∀ (me : Seats), Seats.new = some me → Seats.Inv me := by
  intros; simp_all [Seats.Inv, Seats.raw, Seats.new, Seats.take, Seats.full, Seats.clear, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, BitVec.toNat_eq, Prooc.counted_mod, Prooc.count_some, Prooc.counted_replicate, Prooc.counted_filled, Prooc.counted_set_in, Prooc.counted_set_out, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind [Prooc.counted_le, Prooc.counted_le_size, → Prooc.counted_le_of_zero, Prooc.counted_replicate, Prooc.counted_set_in, Prooc.counted_set_out]

theorem take_safe : ∀ (me : Seats) («at» : BitVec 32), Seats.Inv me → (Seats.take me «at»).isSome := by
  intros; simp_all [Seats.Inv, Seats.raw, Seats.new, Seats.take, Seats.full, Seats.clear, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, BitVec.toNat_eq, Prooc.counted_mod, Prooc.count_some, Prooc.counted_replicate, Prooc.counted_filled, Prooc.counted_set_in, Prooc.counted_set_out] <;> (try split) <;> (try split at *) <;> grind [Prooc.counted_le, Prooc.counted_le_size, → Prooc.counted_le_of_zero, Prooc.counted_replicate, Prooc.counted_set_in, Prooc.counted_set_out]

theorem take_inv : ∀ (me : Seats) («at» : BitVec 32) (me' : Seats) (r : BitVec 8), Seats.Inv me → Seats.take me «at» = some (me', r) → Seats.Inv me' := by
  sorry  -- LEFT: the automatic proof did not close it (draft.py); a person or an agent proves it

theorem full_safe : ∀ (me : Seats), Seats.Inv me → (Seats.full me).isSome := by
  intros; simp_all [Seats.Inv, Seats.raw, Seats.new, Seats.take, Seats.full, Seats.clear, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, BitVec.toNat_eq, Prooc.counted_mod, Prooc.count_some, Prooc.counted_replicate, Prooc.counted_filled, Prooc.counted_set_in, Prooc.counted_set_out] <;> (try split) <;> (try split at *) <;> grind [Prooc.counted_le, Prooc.counted_le_size, → Prooc.counted_le_of_zero, Prooc.counted_replicate, Prooc.counted_set_in, Prooc.counted_set_out]

theorem full_same : ∀ (me : Seats) (me' : Seats) (r : Prooc.Outcome (BitVec 8)), Seats.full me = some (me', r) → me' = me := by
  intros; simp_all [Seats.Inv, Seats.raw, Seats.new, Seats.take, Seats.full, Seats.clear, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, BitVec.toNat_eq, Prooc.counted_mod, Prooc.count_some, Prooc.counted_replicate, Prooc.counted_filled, Prooc.counted_set_in, Prooc.counted_set_out, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind [Prooc.counted_le, Prooc.counted_le_size, → Prooc.counted_le_of_zero, Prooc.counted_replicate, Prooc.counted_set_in, Prooc.counted_set_out]

theorem full_never_ends : ∀ (me : Seats) (me' : Seats) (r : Prooc.Outcome (BitVec 8)), Seats.Inv me → Seats.full me = some (me', r) → r ≠ Prooc.Outcome.ended := by
  intros; simp_all [Seats.Inv, Seats.raw, Seats.new, Seats.take, Seats.full, Seats.clear, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, BitVec.toNat_eq, Prooc.counted_mod, Prooc.count_some, Prooc.counted_replicate, Prooc.counted_filled, Prooc.counted_set_in, Prooc.counted_set_out] <;> (try split) <;> (try split at *) <;> grind [Prooc.counted_le, Prooc.counted_le_size, → Prooc.counted_le_of_zero, Prooc.counted_replicate, Prooc.counted_set_in, Prooc.counted_set_out]

theorem clear_safe : ∀ (me : Seats), Seats.Inv me → (Seats.clear me).isSome := by
  intros; simp_all [Seats.Inv, Seats.raw, Seats.new, Seats.take, Seats.full, Seats.clear, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, BitVec.toNat_eq, Prooc.counted_mod, Prooc.count_some, Prooc.counted_replicate, Prooc.counted_filled, Prooc.counted_set_in, Prooc.counted_set_out] <;> (try split) <;> (try split at *) <;> grind [Prooc.counted_le, Prooc.counted_le_size, → Prooc.counted_le_of_zero, Prooc.counted_replicate, Prooc.counted_set_in, Prooc.counted_set_out]

theorem clear_inv : ∀ (me : Seats) (me' : Seats) (r : Unit), Seats.Inv me → Seats.clear me = some (me', r) → Seats.Inv me' := by
  intros; simp_all [Seats.Inv, Seats.raw, Seats.new, Seats.take, Seats.full, Seats.clear, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, BitVec.toNat_eq, Prooc.counted_mod, Prooc.count_some, Prooc.counted_replicate, Prooc.counted_filled, Prooc.counted_set_in, Prooc.counted_set_out, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind [Prooc.counted_le, Prooc.counted_le_size, → Prooc.counted_le_of_zero, Prooc.counted_replicate, Prooc.counted_set_in, Prooc.counted_set_out]

/-- Everything owed. -/
theorem owed : Seats.Owed :=
  { new_safe, new_inv, take_safe, take_inv, full_safe, full_same, full_never_ends, clear_safe, clear_inv }

end Claims
end Seats
