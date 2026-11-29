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
  intro me «at» me' r hinv htake
  have hinv0 := hinv
  unfold Seats.Inv at hinv
  obtain ⟨⟨hu, ht⟩, hu2, hc2⟩ := hinv
  unfold Seats.take at htake
  by_cases h16 : 16#32 ≤ «at»
  · simp [h16] at htake
    obtain ⟨rfl, -⟩ := htake
    exact hinv0
  have hl : «at».toNat < 16 := by
    rw [BitVec.le_def] at h16
    simp at h16
    omega
  have hget : Prooc.get me.sat «at».toNat = some me.sat[«at».toNat] := Prooc.get_of_lt me.sat hl
  by_cases hs : me.sat[«at».toNat] = 1#8
  · simp [h16, hget, hs] at htake
    obtain ⟨rfl, -⟩ := htake
    exact hinv0
  have hs' : ¬ (me.sat[«at».toNat].setWidth 32 = 1#32) := by
    intro h; apply hs; bv_omega
  have hset : Prooc.set me.sat «at».toNat 1#8 = some (me.sat.set «at».toNat 1#8 hl) :=
    Prooc.set_of_lt me.sat 1#8 hl
  have hT1 : («at» + 1#32).toNat = «at».toNat + 1 := by
    rw [BitVec.toNat_add]; simp <;> omega
  have hle16 : ∀ k, Prooc.counted me.sat k 16 1#8 ≤ 16 := fun k => Prooc.counted_le_size me.sat k 16 1#8
  have htc : me.taken.toNat = Prooc.counted me.sat 0 16 1#8 := by
    have h := congrArg BitVec.toNat ht
    simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
    have := me.taken.isLt
    have := hle16 0
    omega
  have hcz : Prooc.counted me.sat me.used.toNat 16 1#8 = 0 := by
    have h := congrArg BitVec.toNat hc2
    simp [BitVec.toNat_ofNat] at h
    have := hle16 me.used.toNat
    omega
  have hS' : Prooc.counted (me.sat.set «at».toNat 1#8 hl) 0 16 1#8 = Prooc.counted me.sat 0 16 1#8 + 1 := by
    rw [Prooc.counted_set_in me.sat 1#8 1#8 hl (Nat.zero_le _) hl]
    simp [hs]
  have hT : (me.taken + 1#32).toNat = me.taken.toNat + 1 := by
    rw [BitVec.toNat_add]
    have := hle16 0
    simp <;> omega
  have htaken : ((me.taken + 1#32).setWidth 64) = BitVec.ofNat 64 (Prooc.counted (me.sat.set «at».toNat 1#8 hl) 0 16 1#8) := by
    rw [hS']
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hT, htc] <;> omega
  by_cases hA : me.used < «at» + 1#32
  · simp [h16, hget, hs', hset, hA] at htake
    obtain ⟨rfl, rfl⟩ := htake
    unfold Seats.Inv
    dsimp only
    have hA' : me.used.toNat ≤ «at».toNat := by
      rw [BitVec.lt_def, hT1] at hA
      omega
    have hout1 : Prooc.counted (me.sat.set «at».toNat 1#8 hl) («at».toNat + 1) 16 1#8
        = Prooc.counted me.sat («at».toNat + 1) 16 1#8 :=
      Prooc.counted_set_out me.sat 1#8 1#8 hl (Or.inl (Nat.lt_succ_self _))
    have hsplit : Prooc.counted me.sat me.used.toNat 16 1#8
        = Prooc.counted me.sat me.used.toNat («at».toNat + 1) 1#8 + Prooc.counted me.sat («at».toNat + 1) 16 1#8 :=
      Prooc.counted_split me.sat 1#8 (by omega) (by omega)
    have hz : Prooc.counted me.sat («at».toNat + 1) 16 1#8 = 0 := by omega
    refine ⟨⟨?_, htaken⟩, ?_, ?_⟩
    · rw [BitVec.le_def, hT1]
      simp <;> omega
    · rw [hT1]
      omega
    · rw [hT1, hout1, hz]
  · simp [h16, hget, hs', hset, hA] at htake
    obtain ⟨rfl, rfl⟩ := htake
    unfold Seats.Inv
    dsimp only
    have hB : «at».toNat < me.used.toNat := by
      rw [BitVec.lt_def, hT1] at hA
      omega
    have hout2 : Prooc.counted (me.sat.set «at».toNat 1#8 hl) me.used.toNat 16 1#8
        = Prooc.counted me.sat me.used.toNat 16 1#8 :=
      Prooc.counted_set_out me.sat 1#8 1#8 hl (Or.inl hB)
    refine ⟨⟨hu, htaken⟩, hu2, ?_⟩
    rw [hout2, hcz]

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
