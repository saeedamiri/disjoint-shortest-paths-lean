import Mathlib.Data.List.OfFn

namespace DSPP.Sparse.EncodedArcWord

variable {alphabet : ℕ}

/-- Arc identifiers use a fixed width in little-endian order, with no separators. -/
def encode (width : ℕ) (a : Fin alphabet) : List Bool :=
  List.ofFn (fun bit : Fin width => a.val.testBit bit.val)

@[simp] theorem length_encode (width : ℕ) (a : Fin alphabet) :
    (encode width a).length = width := by simp [encode]

def read (alphabet : ℕ) (bits : List Bool) : Option (Fin alphabet) :=
  let a := (BitVec.ofBoolListLE bits).toNat
  if h : a < alphabet then some ⟨a, h⟩ else none

private theorem toNat_encode (width : ℕ) (a : Fin alphabet) (ha : a.val < 2 ^ width) :
    (BitVec.ofBoolListLE (encode width a)).toNat = a.val := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (BitVec.ofBoolListLE (encode width a)).getLsbD i = a.val.testBit i
  rw [BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD]
  by_cases hi : i < width
  · have hi' : i < (encode width a).length := by simpa using hi
    rw [List.getElem?_eq_getElem hi']
    simp [encode]
  · have hi' : (encode width a).length ≤ i := by simpa using Nat.le_of_not_gt hi
    rw [List.getElem?_eq_none hi', Nat.testBit_lt_two_pow
      (ha.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)))]
    rfl

@[simp] theorem read_encode (width : ℕ) (a : Fin alphabet) (ha : a.val < 2 ^ width) :
    read alphabet (encode width a) = some a := by
  simp [read, toNat_encode width a ha, a.isLt]

theorem encode_read {width : ℕ} {bits : List Bool} {a : Fin alphabet}
    (hwidth : bits.length = width) (hread : read alphabet bits = some a) :
    encode width a = bits := by
  subst width
  dsimp only [read] at hread
  split at hread
  · injection hread with ha
    subst a
    apply List.ext_getElem (by simp)
    intro i hi hbits
    simp only [encode, List.getElem_ofFn]
    change (BitVec.ofBoolListLE bits).getLsbD i = bits[i]
    rw [BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbits]
    rfl
  · contradiction

def pack (width : ℕ) (arcs : List (Fin alphabet)) : List Bool :=
  arcs.flatMap (encode width)

@[simp] theorem length_pack (width : ℕ) (arcs : List (Fin alphabet)) :
    (pack width arcs).length = arcs.length * width := by
  induction arcs with
  | nil => simp [pack]
  | cons a arcs ih =>
    change (encode width a ++ pack width arcs).length = (arcs.length + 1) * width
    simp [ih, Nat.succ_mul, Nat.add_comm]

/-- Consume exactly the prescribed number of slots. Zero-width slots still
consume one identifier each and may only encode identifier zero. -/
def unpack (width alphabet : ℕ) : ℕ → List Bool → Option (List (Fin alphabet))
  | 0, bits => if bits.isEmpty then some [] else none
  | count + 1, bits =>
    if width ≤ bits.length then do
      let a ← read alphabet (bits.take width)
      let arcs ← unpack width alphabet count (bits.drop width)
      return a :: arcs
    else none

@[simp] theorem unpack_pack (width : ℕ) (fit : alphabet ≤ 2 ^ width)
    (arcs : List (Fin alphabet)) : unpack width alphabet arcs.length (pack width arcs) = some arcs := by
  induction arcs with
  | nil => rfl
  | cons a arcs ih =>
    have htake : (encode width a ++ pack width arcs).take width = encode width a := by
      simpa only [length_encode] using List.take_append_length (l₁ := encode width a) (l₂ := pack width arcs)
    have hdrop : (encode width a ++ pack width arcs).drop width = pack width arcs := by
      simpa only [length_encode] using List.drop_append_length (l₁ := encode width a) (l₂ := pack width arcs)
    have hlen : width ≤ (encode width a ++ pack width arcs).length := by simp
    change unpack width alphabet (arcs.length + 1) (encode width a ++ pack width arcs) = _
    rw [unpack]
    simp only [hlen, ↓reduceIte, htake, hdrop, read_encode width a (a.isLt.trans_le fit), ih]
    rfl

theorem pack_unpack {width count : ℕ} {bits : List Bool} {arcs : List (Fin alphabet)}
    (h : unpack width alphabet count bits = some arcs) : arcs.length = count ∧ pack width arcs = bits := by
  induction count generalizing bits arcs with
  | zero =>
    cases bits <;> simp [unpack] at h
    subst arcs
    simp [pack]
  | succ count ih =>
    unfold unpack at h
    split at h
    · rename_i hlen
      cases hread : read alphabet (bits.take width) with
      | none => simp [hread] at h
      | some a =>
        cases hrest : unpack width alphabet count (bits.drop width) with
        | none => simp [hread, hrest] at h
        | some rest =>
          rw [hread, hrest] at h
          change some (a :: rest) = some arcs at h
          injection h with h
          subst arcs
          obtain ⟨hcount, hpack⟩ := ih hrest
          refine ⟨by simp [hcount], ?_⟩
          change encode width a ++ pack width rest = bits
          rw [encode_read (by simp [Nat.min_eq_left hlen]) hread, hpack, List.take_append_drop]
    · contradiction

end DSPP.Sparse.EncodedArcWord
