import DSPP.Logarithmic.Solver

namespace DSPP.Logarithmic

open CellEnumeration

/-- A coefficient independent of the number of vertices. -/
def descriptionFactor (k : ℕ) : ℕ :=
  2 ^ (2 * k) * (1 + (k + 2) ^ 3 * k.factorial * (2 * k + 2) ^ 2)

theorem descriptionBound_power (k n : ℕ) :
    descriptionBound k n ≤ descriptionFactor k * (n + 1) ^ (3 * k + 3) := by
  let q := n + 1
  have hb : n + 2 ≤ 2 * q := by dsimp [q]; omega
  have hd : n * k + 2 ≤ (k + 2) * q := by
    dsimp [q]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_comm k n]
    omega
  have h1 : 1 ≤ q ^ (k + 3) := by exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have he : 2 * k + (k + 3) = 3 * k + 3 := by omega
  unfold descriptionBound descriptionFactor
  change _ ≤ _ * q ^ (3 * k + 3)
  calc
    _ ≤ (2 * q) ^ (2 * k) *
      (q ^ (k + 3) + q ^ k * ((k + 2) * q) ^ 3 * k.factorial * (2 * k + 2) ^ 2) := by
        gcongr
        exact Nat.le_succ n
    _ = 2 ^ (2 * k) * (1 + (k + 2) ^ 3 * k.factorial * (2 * k + 2) ^ 2) *
          q ^ (3 * k + 3) := by
      rw [mul_pow, mul_pow, ← he, pow_add q (2 * k) (k + 3), pow_add q k 3]
      ring

theorem endpointBudget_power (k n W : ℕ) :
    endpointBudget k n W ≤ (k + 1) ^ W * (n + 1) ^ (2 * W) := by
  unfold endpointBudget
  rw [pow_mul, ← mul_pow]
  apply Nat.pow_le_pow_left
  have h : n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ n) 2
  have h' : 1 ≤ (n + 1) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left k h) h'

private theorem log2_mono_of_pos {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    a.log2 ≤ b.log2 :=
  (Nat.le_log2 (Nat.ne_of_gt (ha.trans_le hab))).mpr
    (((Nat.le_log2 (Nat.ne_of_gt ha)).mp le_rfl).trans hab)


theorem solverWidth_log (k : ℕ) (hk : 0 < k) :
    solverWidth k ≤ 1512 * (k * Nat.log2 (k + 1)) := by
  have hlog : k.log2 ≤ (k + 1).log2 := log2_mono_of_pos hk (Nat.le_succ k)
  have h1 : 1 ≤ Nat.log2 (k + 1) := by
    have h := log2_mono_of_pos (show 0 < 2 by decide) (show 2 ≤ k + 1 by omega)
    exact h
  have hh : k.log2 + 2 ≤ 3 * (k + 1).log2 := by omega
  calc
    solverWidth k ≤ (504 * k) * (3 * (k + 1).log2) := Nat.mul_le_mul_left _ hh
    _ = _ := by ring

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

/-- Count the description records, all potential coordinate-comparison visits and
mask equality probes in the production generator. -/
def cellGenerationSlots (tests : CellTests V k) (vertices : List V) : ℕ :=
  let ds := descriptions vertices k
  ds.length * (Fintype.card V + 1) * (6 * k + 1) +
    (dedupMasks (ds.map tests.mask)).2

theorem cellGenerationSlots_le (tests : CellTests V k) {vertices : List V}
    (h : vertices.Nodup) :
    cellGenerationSlots tests vertices ≤
      descriptionBound k (Fintype.card V) * (Fintype.card V + 1) * (6 * k + 1) +
        descriptionBound k (Fintype.card V) ^ 2 := by
  unfold cellGenerationSlots
  dsimp only
  have hd : (descriptions vertices k).length ≤ descriptionBound k (Fintype.card V) := by
    classical
    rw [← List.toFinset_card_of_nodup (descriptions_nodup h k)]
    exact (Finset.card_le_univ _).trans (cellIndex_card_le V k)
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd))
    (generation_dedup_bound tests _ (descriptions_nodup h k))

/-- The budget for the normalized solver. The supplied vertex order and input
comparison primitive are fixed by preprocessing. Slots may include a bounded
list or mask operation on the corresponding cell, row, or tuple. -/
def normalizedSlots {G : Instance V k} (input : TableInput G) (tests : CellTests V k) : ℕ :=
  cellGenerationSlots tests input.vertices +
    tableSlots input (solverWidth k) (cellsFor tests input.vertices)

def slotCoefficient (k : ℕ) : ℕ :=
  5 + k + solverWidth k + descriptionFactor k + (k + 1) ^ solverWidth k +
    arrangementFactor (solverWidth k)

def slotDegree (k : ℕ) : ℕ := 3 * k + 3 + 2 * solverWidth k

private theorem slotDegree_log {k : ℕ} (hk : 0 < k) :
    slotDegree k ≤ 3030 * (k * (k + 1).log2) := by
  have hW := solverWidth_log k hk
  have h1 : 1 ≤ (k + 1).log2 :=
    log2_mono_of_pos (show 0 < 2 by decide) (show 2 ≤ k + 1 by omega)
  have h := Nat.mul_le_mul_left k h1
  simp only [Nat.mul_one] at h
  unfold slotDegree
  omega

set_option maxHeartbeats 1500000 in
private theorem tablePolynomial_bound (B n m S W A : ℕ) (hB : 1 ≤ B)
    (hn : n ≤ B) (hm : m ≤ B) (hS : S ≤ B) (hW : W ≤ B) (hA : A ≤ B) :
    (n + 1) * m * (S + 1) +
      m * ((W + 1) * S + S + S ^ 2 +
        S * (n + (n * (1 + S * (W + 1) + (S * (W + 1)) ^ 2) + S * W) +
          (2 * W + 1) * (A * S ^ 2) + splitSlots m (m * S) (A * S ^ 2))) +
      m * S ≤ 30 * B ^ 9 := by
  unfold splitSlots
  calc
    _ ≤ (B + 1) * B * (B + 1) +
        B * ((B + 1) * B + B + B ^ 2 +
          B * (B + (B * (1 + B * (B + 1) + (B * (B + 1)) ^ 2) + B * B) +
            (2 * B + 1) * (B * B ^ 2) + (B + B ^ 2 * (1 + (B * B ^ 2) * (1 + 2 * (B * B)))))) +
        B * B := by gcongr
    _ = 2 * B ^ 9 + 2 * B ^ 7 + 4 * B ^ 6 + 3 * B ^ 5 + 3 * B ^ 4 + 6 * B ^ 3 + 5 * B ^ 2 + B := by
      ring
    _ ≤ _ := by
      have hp (i : ℕ) (hi : i ≤ 9) : B ^ i ≤ B ^ 9 := Nat.pow_le_pow_right hB hi
      have h2 := hp 2 (by decide)
      have h3 := hp 3 (by decide)
      have h4 := hp 4 (by decide)
      have h5 := hp 5 (by decide)
      have h6 := hp 6 (by decide)
      have h7 := hp 7 (by decide)
      have h := hp 1 (by decide)
      simp only [pow_one] at h
      omega

set_option maxHeartbeats 1500000 in
/-- Explicit bound with a constant in the exponent independent of the input and
parameter. The base 1 + n also covers empty finite alphabets. -/
theorem normalizedSlots_le {G : Instance V k} (input : TableInput G) (tests : CellTests V k) :
    normalizedSlots input tests ≤ 60 * slotCoefficient k ^ 9 *
      (Fintype.card V + 1) ^ (27270 * (k * (k + 1).log2)) := by
  let n := Fintype.card V
  let D := descriptionBound k n
  let W := solverWidth k
  let S := endpointBudget k n W
  let A := arrangementFactor W
  let B := slotCoefficient k * (n + 1) ^ slotDegree k
  have hk : 0 < k := by have := G.two_le_k; omega
  let _ : NeZero k := ⟨hk.ne'⟩
  have hq : 1 ≤ n + 1 := Nat.succ_pos _
  have hpower (i : ℕ) (hi : i ≤ slotDegree k) :
      (n + 1) ^ i ≤ (n + 1) ^ slotDegree k := Nat.pow_le_pow_right hq hi
  have hB : 1 ≤ B := Nat.one_le_iff_ne_zero.mpr (by
    dsimp [B, slotCoefficient, W]
    positivity)
  have hCo (c : ℕ) (hc : c ≤ slotCoefficient k) (i : ℕ) (hi : i ≤ slotDegree k) :
      c * (n + 1) ^ i ≤ B := Nat.mul_le_mul hc (hpower i hi)
  have hconst (c : ℕ) (hc : c ≤ slotCoefficient k) : c ≤ B := by
    simpa using hCo c hc 0 (Nat.zero_le _)
  have hn : n + 1 ≤ B := by
    simpa using hCo 1 (by unfold slotCoefficient; omega) 1 (by unfold slotDegree; omega)
  have hd : D ≤ B :=
    (descriptionBound_power k n).trans (hCo _ (by unfold slotCoefficient; omega) _
      (by unfold slotDegree; omega))
  have hs : S ≤ B :=
    (endpointBudget_power k n W).trans (hCo _ (by unfold W slotCoefficient; omega) _
      (by unfold W slotDegree; omega))
  have hw : W ≤ B := hconst _ (by unfold W slotCoefficient; omega)
  have ha : A ≤ B := hconst _ (by unfold A W slotCoefficient; omega)
  have hkk : k ≤ B := hconst _ (by unfold slotCoefficient; omega)
  have hm : (cellsFor tests input.vertices).length ≤ B :=
    (cellsFor_length_le tests input.vertices_nodup).trans hd
  have ht : tableSlots input W (cellsFor tests input.vertices) ≤ 30 * B ^ 9 :=
    (tableSlots_le input W _).trans (tablePolynomial_bound B n _ S W A hB (by omega) hm hs hw ha)
  have hg : cellGenerationSlots tests input.vertices ≤ 30 * B ^ 9 := by
    refine (cellGenerationSlots_le tests input.vertices_nodup).trans ?_
    calc
      D * (n + 1) * (6 * k + 1) + D ^ 2 ≤ B * B * (6 * B + B) + B ^ 2 := by gcongr
      _ = 7 * B ^ 3 + B ^ 2 := by ring
      _ ≤ _ := by
        have h2 := Nat.pow_le_pow_right hB (show 2 ≤ 9 by decide)
        have h3 := Nat.pow_le_pow_right hB (show 3 ≤ 9 by decide)
        omega
  calc
    _ ≤ 30 * B ^ 9 + 30 * B ^ 9 := Nat.add_le_add hg ht
    _ = 60 * B ^ 9 := by ring
    _ = 60 * slotCoefficient k ^ 9 * (n + 1) ^ (9 * slotDegree k) := by
      unfold B
      rw [mul_pow, ← pow_mul, Nat.mul_comm (slotDegree k) 9, ← Nat.mul_assoc]
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_right hq
      have h := Nat.mul_le_mul_left 9 (slotDegree_log hk)
      simpa only [← Nat.mul_assoc] using h

end DSPP.Logarithmic
