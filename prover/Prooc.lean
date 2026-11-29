/-! The primitives: the only ways a generated model touches memory, and how a loop says what
happened. Written by hand, once. A read or a write outside an array or a view is `none`: a memory
error, which a class's safety theorems say never happens. -/
namespace Prooc

def get (v : Vector α n) (i : Nat) : Option α := v[i]?

def set (v : Vector α n) (i : Nat) (x : α) : Option (Vector α n) :=
  if h : i < n then some (v.set i x h) else none

/-- Inside the array, a read is the element. -/
theorem get_of_lt (v : Vector α n) (h : i < n) : get v i = some v[i] := by
  simp [get, h]

/-- Inside the array, a write is the array with that element changed. -/
theorem set_of_lt (v : Vector α n) (x : α) (h : i < n) : set v i x = some (v.set i x h) := by
  simp [set, h]

/-- A shift by an amount known only when it runs. In C++ a shift by the width or more is undefined,
so here it is `none`, as a read outside an array is. -/
def shl (x : BitVec w) (n : Nat) : Option (BitVec w) := if n < w then some (x <<< n) else none

def shr (x : BitVec w) (n : Nat) : Option (BitVec w) := if n < w then some (x >>> n) else none

/-- Below the width, a shift is the shift. -/
theorem shl_of_lt (x : BitVec w) (h : n < w) : shl x n = some (x <<< n) := by simp [shl, h]

theorem shr_of_lt (x : BitVec w) (h : n < w) : shr x n = some (x >>> n) := by simp [shr, h]

/-- A division by a number known only when it runs. In C++ a division by zero is undefined, so
here it is `none`. -/
def div (x y : BitVec w) : Option (BitVec w) := if y = 0 then none else some (x / y)

def mod (x y : BitVec w) : Option (BitVec w) := if y = 0 then none else some (x % y)

/-- `+` and `-` of two signed numbers. In C++ an overflow is undefined, so here it is `none`, as a
read outside an array is. -/
def sadd (x y : BitVec w) : Option (BitVec w) := if x.saddOverflow y then none else some (x + y)

def ssub (x y : BitVec w) : Option (BitVec w) := if x.ssubOverflow y then none else some (x - y)

/-- Where it does not overflow, it is the sum, or the difference. -/
theorem sadd_of_not (h : x.saddOverflow y = false) : sadd x y = some (x + y) := by simp [sadd, h]

theorem ssub_of_not (h : x.ssubOverflow y = false) : ssub x y = some (x - y) := by simp [ssub, h]

/-- The byte view (model/Bytes.hpp): bytes that are someone else's, read only. No object in C++ is
2^63 bytes or more, so its size fits the 64 bits `size()` gives. -/
structure Bytes where
  bytes : Array (BitVec 8)
  small : bytes.size < 2 ^ 63

namespace Bytes

def size (b : Bytes) : BitVec 64 := BitVec.ofNat 64 b.bytes.size

def read (b : Bytes) (i : Nat) : Option (BitVec 8) := b.bytes[i]?

/-- `size()` is the number of bytes: nothing is lost in 64 bits. -/
theorem size_toNat (b : Bytes) : b.size.toNat = b.bytes.size := by
  have := b.small
  simp [size]
  omega

/-- `size()` is a number of 64 bits when, and only when, the bytes are that many. -/
theorem size_eq (b : Bytes) (c : BitVec 64) : b.size = c ↔ b.bytes.size = c.toNat := by
  have := b.small
  constructor
  · intro h; subst h; simp [size]; omega
  · intro h; apply BitVec.eq_of_toNat_eq; simp [size, h]

/-- n bytes of a view from j, handed on as a view of their own (`p + j, n`): `none` if they are
not all in it. -/
def sub (b : Bytes) (j n : Nat) : Option Bytes :=
  if h : j + n ≤ b.bytes.size then
    some ⟨b.bytes.extract j (j + n), by have := b.small; simp [Array.size_extract]; omega⟩
  else none

/-- n bytes of an array from j, handed on as a view: `none` if they are not all in it. -/
def ofArray (v : Vector (BitVec 8) m) (j n : Nat) : Option Bytes :=
  if h : j + n ≤ m ∧ m < 2 ^ 63 then
    some ⟨v.toArray.extract j (j + n), by simp [Array.size_extract]; omega⟩
  else none

/-- For claims: byte `i` of the view, and 0 outside it. (`read` is what the model uses: it fails outside.) -/
def byte (b : Bytes) (i : Nat) : BitVec 8 := b.bytes.getD i 0

/-- Inside the view, a read is the byte. -/
theorem read_of_lt (b : Bytes) (h : i < b.bytes.size) : b.read i = some (b.byte i) := by
  simp [Bytes.read, Bytes.byte, h]

/-- For the comparison with the C++ only: a view of the bytes a line of hex names. -/
def ofHex (s : String) : Bytes :=
  let digit (c : Char) : Nat :=
    if c.isDigit then c.toNat - '0'.toNat else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10 else 0
  let rec pairs : List Char → List (BitVec 8)
    | a :: b :: rest => BitVec.ofNat 8 (digit a * 16 + digit b) :: pairs rest
    | _ => []
  let a := (pairs s.toList).toArray
  if h : a.size < 2 ^ 63 then ⟨a, h⟩ else ⟨#[], by decide⟩

end Bytes

-- Each copy is its bounds and its bytes, defined apart: what is owed of memory is only the bounds,
-- so a proof of safety need not write out the bytes (of 2048 of them, too many for the kernel to
-- check); a proof of what they are unfolds `copied`, `filled` or `copiedOwn` as well.

/-- The array with n bytes of a view, from j, at k. -/
def copied (v : Vector (BitVec 8) m) (k : Nat) (b : Bytes) (j n : Nat) : Vector (BitVec 8) m :=
  Vector.ofFn fun i => if k ≤ i.val ∧ i.val < k + n then b.byte (j + (i.val - k)) else v[i]

/-- `memcpy` of n bytes from a view, at j, into an array, at k: `none` if either is passed, as a
read or a write outside an array is. -/
def copyIn (v : Vector (BitVec 8) m) (k : Nat) (b : Bytes) (j n : Nat) : Option (Vector (BitVec 8) m) :=
  if k + n ≤ m ∧ j + n ≤ b.bytes.size then some (copied v k b j n) else none

/-- n bytes of an array from k are read where they stand (by what is given them, unread): `none`
if they are not all in it. -/
def span (v : Vector α m) (k n : Nat) : Option Unit := if k + n ≤ m then some () else none

/-- The array with n bytes, from k, set to one byte. -/
def filled (v : Vector (BitVec 8) m) (k : Nat) (b : BitVec 8) (n : Nat) : Vector (BitVec 8) m :=
  Vector.ofFn fun i => if k ≤ i.val ∧ i.val < k + n then b else v[i]

/-- `memset` of n bytes of an array, from k, to one byte: `none` if they are not all in it. -/
def fill (v : Vector (BitVec 8) m) (k : Nat) (b : BitVec 8) (n : Nat) : Option (Vector (BitVec 8) m) :=
  if k + n ≤ m then some (filled v k b n) else none

-- `std::count`, and what proofs of a count rest on (each proved here, by the kernel; only the
-- definitions are trusted to be what the C++ does, which the comparison with the C++ checks)

/-- How many of the elements of an array from k up to n equal x. -/
def counted (v : Vector (BitVec w) m) (k n : Nat) (x : BitVec w) : Nat :=
  ((v.toList.drop k).take (n - k)).count x

/-- `std::count( v + k, v + n, x )`: how many of the elements from k up to n equal x; `none`
unless the range is within the array, and does not begin past its end (k ≤ n ≤ m), as C++ reads
nothing outside it. -/
def count (v : Vector (BitVec w) m) (k n : Nat) (x : BitVec w) : Option (BitVec 64) :=
  if k ≤ n ∧ n ≤ m then some (BitVec.ofNat 64 (counted v k n x)) else none

/-- A count is at most the length of its range. -/
theorem counted_le (v : Vector (BitVec w) m) (k n : Nat) (x : BitVec w) : counted v k n x ≤ n - k := by
  unfold counted
  refine Nat.le_trans (List.count_le_length) ?_
  simp; omega

/-- A count is at most the length of the array. -/
theorem counted_le_size (v : Vector (BitVec w) m) (k n : Nat) (x : BitVec w) : counted v k n x ≤ m := by
  unfold counted
  refine Nat.le_trans (List.count_le_length) ?_
  simp; omega

/-- A count is a number of any width the array's length fits: its value there is the count
(as `(BitVec.ofNat u c).toNat` is written once simp has had it, `c % 2 ^ u`). -/
theorem counted_mod (v : Vector (BitVec w) m) (k n : Nat) (x : BitVec w) (h : m < b) :
    counted v k n x % b = counted v k n x :=
  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (counted_le_size v k n x) h)

/-- A count over a range is the counts over its two parts. -/
theorem counted_split (v : Vector (BitVec w) m) (x : BitVec w) (h1 : k ≤ j) (h2 : j ≤ n) :
    counted v k n x = counted v k j x + counted v j n x := by
  unfold counted
  have e : n - k = (j - k) + (n - j) := by omega
  rw [e, List.take_add, List.count_append, List.drop_drop]
  rw [show k + (j - k) = j by omega]

/-- Where nothing is counted from j to n, the count from 0 to n is at most j. (From 0, so that
every name in it is in its hypothesis, as grind needs to use it.) -/
theorem counted_le_of_zero (v : Vector (BitVec w) m) (x : BitVec w) (h0 : counted v j n x = 0) (h2 : j ≤ n) :
    counted v 0 n x ≤ j := by
  rw [counted_split v x (Nat.zero_le j) h2, h0]
  have := counted_le v 0 j x
  omega

/-- A count over one element: 1 if it is x. -/
theorem counted_one (v : Vector (BitVec w) m) (x : BitVec w) (h : i < m) :
    counted v i (i + 1) x = if v[i] = x then 1 else 0 := by
  unfold counted
  simp [List.take_one, List.head?_drop, h, List.count_singleton]

/-- An element set outside a range leaves its count as it was. -/
theorem counted_set_out (v : Vector (BitVec w) m) (x y : BitVec w) (h : i < m) (hi : i < k ∨ n ≤ i) :
    counted (v.set i y h) k n x = counted v k n x := by
  unfold counted
  rcases hi with hi | hi
  · simp [Vector.toList_set, List.drop_set_of_lt hi]
  · simp only [Vector.toList_set, List.drop_set]
    split
    · rfl
    · rw [List.take_set_of_le (by omega)]

/-- An element set inside a range: the count loses what it was, and gains what it is. -/
theorem counted_set_in (v : Vector (BitVec w) m) (x y : BitVec w) (h : i < m) (hk : k ≤ i) (hn : i < n) :
    counted (v.set i y h) k n x = counted v k n x - (if v[i] = x then 1 else 0) + (if y = x then 1 else 0) := by
  rw [counted_split (v.set i y h) x hk (Nat.le_of_lt hn), counted_split (v.set i y h) x (Nat.le_succ i) hn,
      counted_split v x hk (Nat.le_of_lt hn), counted_split v x (Nat.le_succ i) hn,
      counted_set_out v x y h (Or.inr (Nat.le_refl i)), counted_set_out v x y h (Or.inl (Nat.lt_succ_self i)),
      counted_one _ x h, counted_one v x h]
  simp only [Vector.getElem_set_self]
  split <;> split <;> omega

/-- An array of b only counts no x but b. -/
theorem counted_replicate (b x : BitVec w) (hb : b ≠ x) : counted (Vector.replicate m b) k n x = 0 := by
  unfold counted
  rw [List.count_eq_zero]
  intro hx
  have := List.mem_of_mem_drop (List.mem_of_mem_take hx)
  simp at this
  exact hb this.2.symm

/-- An array filled whole with b (a `memset` of all of it) counts no x but b. -/
theorem counted_filled (v : Vector (BitVec 8) m) (b x : BitVec 8) (hb : b ≠ x) : counted (filled v 0 b m) k n x = 0 := by
  have : filled v 0 b m = Vector.replicate m b := by
    ext i hi; simp [filled]
  rw [this]; exact counted_replicate b x hb

/-- Within the array, a count has a value: the number counted. -/
theorem count_some (v : Vector (BitVec w) m) (x : BitVec w) (h1 : k ≤ n) (h2 : n ≤ m) :
    count v k n x = some (BitVec.ofNat 64 (counted v k n x)) := by
  simp [count, h1, h2]

/-- A count that has a value is the number counted, of a range within the array. -/
theorem count_toNat (v : Vector (BitVec w) m) (x : BitVec w) (hm : m < 2 ^ 64) (h : count v k n x = some r) :
    r.toNat = counted v k n x ∧ k ≤ n ∧ n ≤ m := by
  unfold count at h
  split at h
  · rename_i hr
    simp only [Option.some.injEq] at h
    subst h
    have := counted_le v k n x
    refine ⟨?_, hr⟩
    simp only [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt; omega
  · simp at h

/-- The array with n bytes of another, from j, at k. -/
def copiedOwn (v : Vector (BitVec 8) m) (k : Nat) (s : Vector (BitVec 8) p) (j n : Nat) : Vector (BitVec 8) m :=
  Vector.ofFn fun i => if k ≤ i.val ∧ i.val < k + n then s.toArray.getD (j + (i.val - k)) 0 else v[i]

/-- `memcpy` of n bytes from another array of the object, at j, into one, at k. -/
def copyOwn (v : Vector (BitVec 8) m) (k : Nat) (s : Vector (BitVec 8) p) (j n : Nat) : Option (Vector (BitVec 8) m) :=
  if k + n ≤ m ∧ j + n ≤ p then some (copiedOwn v k s j n) else none

/-- The bytes of a number as the machine keeps them, its lowest first. That every machine it runs
on keeps them so (little-endian) is assumed, a falsehood chosen knowingly (K4): the comparison with
the C++ runs on one, and would see it otherwise. -/
def bytesOf (x : BitVec w) : Vector (BitVec 8) (w / 8) := Vector.ofFn fun i => (x >>> (8 * i.val)).setWidth 8

/-- A number of w bits made of bytes, the lowest first (as `bytesOf` keeps them). -/
def ofBytes (w : Nat) (v : Vector (BitVec 8) m) : BitVec w :=
  (List.range m).foldl (fun acc i => acc ||| ((v.toArray.getD i 0).setWidth w <<< (8 * i))) 0

/-- A number with its bytes in the other order (`__bswap_64`, what `htobe64` and `be64toh` are
on a little-endian machine). -/
def bswap (x : BitVec w) : BitVec w := ofBytes w (bytesOf x).reverse

/-- Within both, a copy has a result. -/
theorem copyIn_isSome (v : Vector (BitVec 8) m) (b : Bytes) (h1 : k + n ≤ m) (h2 : j + n ≤ b.bytes.size) :
    (copyIn v k b j n).isSome := by simp [copyIn, h1, h2]

theorem copyOwn_isSome (v : Vector (BitVec 8) m) (s : Vector (BitVec 8) p) (h1 : k + n ≤ m) (h2 : j + n ≤ p) :
    (copyOwn v k s j n).isSome := by simp [copyOwn, h1, h2]

/-- What a round of a loop says: go round again, the loop is done, or the method returns. -/
inductive Step (σ ρ : Type) where
  | next : σ → Step σ ρ
  | done : σ → Step σ ρ
  | ret : ρ → Step σ ρ

/-- For proofs about a loop: it is done (it did not run out of rounds, commit a memory error, or
return), and what it hands back satisfies `P`. -/
def DoneWith (r : Option (Step σ ρ)) (P : σ → Prop) : Prop := ∃ s, r = some (.done s) ∧ P s

@[simp] theorem doneWith_done (s : σ) (P : σ → Prop) : DoneWith (ρ := ρ) (some (.done s)) P ↔ P s := by
  simp [DoneWith]

theorem DoneWith.some (h : DoneWith r P) : ∃ s, r = some (Step.done s) ∧ P s := h

/-- A call of a function outside the program, by its contract: `none` where what the call is
handed does not keep the contract (a memory error, as a read outside an array is); else its answer. -/
def outside (ok : Prop) [Decidable ok] (r : α) : Option α := if ok then some r else none

/-- What the function gives back: a value the world chooses, within what its contract says (lo to
hi); `world` ranges over everything, so every such value is reached. -/
def pick (width : Nat) (lo hi : Int) (w : BitVec 64) : BitVec width :=
  BitVec.ofInt width (if lo ≤ w.toInt ∧ w.toInt ≤ hi then w.toInt else lo)

/-- The bytes it writes, at k, n of them: what the world says (its words 1, 2, ...). -/
def scribble (v : Vector (BitVec 8) m) (k n : Nat) (world : Nat → BitVec 64) : Vector (BitVec 8) m :=
  Vector.ofFn fun i => if k ≤ i.val ∧ i.val < k + n then (world (1 + (i.val - k))).setWidth 8 else v[i]

/-- For the comparison with the C++ only: a world, the same one the C++'s stand-in for the function
answers by (splitmix64). -/
def seeded (i : Nat) : BitVec 64 :=
  let z := BitVec.ofNat 64 (i + 1) * 0x9E3779B97F4A7C15#64
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9#64
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB#64
  z ^^^ (z >>> 31)

/-- What a counting loop rests on, said once for every loop: if each round, from a state where `P`
holds, either goes round again to a state where `P` holds and `measure` is less, or says the loop
is done in a state where `Q` holds, then within `measure + 1` rounds the loop is done, where `Q`
holds. For a loop `for ( i = a; i < b; i++ )` the measure is b less i. -/
theorem done_within {σ ρ : Type} (round : σ → Option (Step σ ρ)) (loop : Nat → σ → Option (Step σ ρ))
    (hs : ∀ left s, loop (left + 1) s = (round s).bind fun r => match r with
      | .next s' => loop left s' | .done s' => some (.done s') | .ret r => some (.ret r))
    (measure : σ → Nat) (P Q : σ → Prop)
    (hround : ∀ s, P s → (∃ s', round s = some (.next s') ∧ P s' ∧ measure s' < measure s) ∨
                          (∃ s', round s = some (.done s') ∧ Q s')) :
    ∀ left s, P s → measure s < left → DoneWith (loop left s) Q := by
  intro left
  induction left with
  | zero => intro s _ h; omega
  | succ left ih =>
    intro s hp hm
    rw [hs]
    rcases hround s hp with ⟨s', hr, hp', hm'⟩ | ⟨s', hr, hq⟩
    · simp [hr]; exact ih s' hp' (by omega)
    · simp [hr, hq]

/-- For proofs: there is a result (no memory error, and the rounds were enough), and it satisfies `P`. -/
def Ok (r : Option α) (P : α → Prop) : Prop := ∃ s, r = some s ∧ P s

@[simp] theorem ok_some (s : α) (P : α → Prop) : Ok (some s) P ↔ P s := by
  simp [Ok]

theorem Ok.isSome (h : Ok r P) : r.isSome := by
  obtain ⟨s, rfl, _⟩ := h; rfl

/-- What follows a step that is known to have a result. -/
theorem ok_bind {r : Option β} {f : β → Option α} {Q : β → Prop} {P : α → Prop}
    (h : Ok r Q) (hf : ∀ s, Q s → Ok (f s) P) : Ok (r.bind f) P := by
  obtain ⟨s, rfl, hq⟩ := h
  simpa using hf s hq

/-- What follows a loop that is known to be done. -/
theorem ok_bind_done {r : Option (Step σ ρ)} {f : Step σ ρ → Option α} {Q : σ → Prop} {P : α → Prop}
    (h : DoneWith r Q) (hf : ∀ s, Q s → Ok (f (.done s)) P) : Ok (r.bind f) P := by
  obtain ⟨s, rfl, hq⟩ := h
  simpa using hf s hq

/-- What a method that may throw, or end the process, gives back: what it returns; that it threw;
or that the process ended (`assert`, `exit`, `abort`). What is thrown is not read (it is made of
literals alone: the generator checked), so it says nothing of the state; the state a throw leaves
is the state the method had made by then. After an end nothing of the program runs, so nothing is
owed of the state it leaves. -/
inductive Outcome (α : Type) where
  | gave : α → Outcome α
  | thrown : Outcome α
  | ended : Outcome α

end Prooc
