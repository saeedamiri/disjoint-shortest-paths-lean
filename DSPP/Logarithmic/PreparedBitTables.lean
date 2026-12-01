import DSPP.Logarithmic.PreparedBitScan

namespace DSPP.Logarithmic.Preprocess

open DirectedInput

variable {n : Nat}

/-- Each step of the fold uses the measured weight query once. Its result
feeds the same extension and optional minimum as the uninstrumented fold.
The previous row access, option fields and loop state use padded words. -/
def preparedRelaxFold (query : Fin n → Fin n → PreparedBitRun (Option Nat))
    (access : Nat) (previous : Row n) (u : Fin n) (vs : List (Fin n)) (best : Option Nat) :
    PreparedBitRun (Option Nat) :=
  preparedRunFold (fun b v =>
    let w := query u v
    let r := relaxArithmetic b w.1 (previous.get v)
    (r.1, w.2 + preparedArithmeticWork r.2 + 12 * access)) vs best

theorem preparedRelaxFold_result
    (query : Fin n → Fin n → PreparedBitRun (Option Nat))
    (access : Nat) (previous : Row n) (u : Fin n) (vs : List (Fin n)) (best : Option Nat) :
    (preparedRelaxFold query access previous u vs best).1 =
      (foldRelaxArithmetic (fun a b => (query a b).1) previous u vs best).1 := by
  induction vs generalizing best with
  | nil => rfl
  | cons v vs ih =>
    simp only [preparedRelaxFold, preparedRunFold, foldRelaxArithmetic] at ih ⊢
    exact ih _

theorem preparedRelaxFold_work
    (query : Fin n → Fin n → PreparedBitRun (Option Nat))
    (access : Nat) (previous : Row n) (u : Fin n) (vs : List (Fin n)) (best : Option Nat) :
    (preparedRelaxFold query access previous u vs best).2 =
      (foldRelaxArithmetic (fun a b => (query a b).1) previous u vs best).2.1 +
        (vs.map (fun v => (query u v).2)).sum + vs.length * (12 * access) := by
  induction vs generalizing best with
  | nil => simp [preparedRelaxFold, preparedRunFold, foldRelaxArithmetic]
  | cons v vs ih =>
    let r := relaxArithmetic best (query u v).1 (previous.get v)
    have hi := ih r.1
    change (query u v).2 + preparedArithmeticWork r.2 + 12 * access +
        (preparedRelaxFold query access previous u vs r.1).2 =
      (preparedArithmeticWork r.2 + (foldRelaxArithmetic (fun a b => (query a b).1)
        previous u vs r.1).2.1) +
        ((query u v).2 + (vs.map (fun v => (query u v).2)).sum) +
        (vs.length + 1) * (12 * access)
    rw [hi, Nat.succ_mul]
    ring

def preparedRelaxRound (query : Fin n → Fin n → PreparedBitRun (Option Nat))
    (access : Nat) (previous : Row n) : PreparedBitRun (Row n) :=
  preparedRunVector fun u =>
    let column := preparedRelaxFold query access previous u (List.finRange n) (previous.get u)
    (column.1, column.2 + (n + 6) * access)

/-- All ordered pairs occur in each relaxation round, including diagonals and
missing labels. A fresh query is performed even when the previous row's
entry is absent. -/
theorem preparedRelaxRound_work (query : Fin n → Fin n → PreparedBitRun (Option Nat))
    (access : Nat) (previous : Row n) :
    (preparedRelaxRound query access previous).2 =
      (roundArithmetic (fun a b => (query a b).1) previous).2 +
        (∑ u : Fin n, ∑ v : Fin n, (query u v).2) +
        n * (n * (12 * access) + (n + 6) * access) := by
  unfold preparedRelaxRound preparedRunVector roundArithmetic
  simp only [Vector.get_ofFn, preparedRelaxFold_work, List.length_finRange,
    ← List.ofFn_eq_map, List.sum_ofFn, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  ring

theorem preparedRelaxRound_result (query : Fin n → Fin n → PreparedBitRun (Option Nat))
    (access : Nat) (previous : Row n) :
    (preparedRelaxRound query access previous).1 =
      step (fun a b => (query a b).1) previous := by
  unfold preparedRelaxRound
  rw [← roundArithmetic_result (fun a b => (query a b).1) previous]
  ext u
  simp [roundArithmetic, preparedRelaxFold_result]

def preparedRelaxTarget (query : Fin n → Fin n → PreparedBitRun (Option Nat))
    (access : Nat) (target : Fin n) : Nat → PreparedBitRun (Row n)
  | 0 => (initial target, (n * 5 + 2) * access)
  | r + 1 =>
    let old := preparedRelaxTarget query access target r
    let next := preparedRelaxRound query access old.1
    (next.1, old.2 + next.2 + 3 * access)

theorem preparedRelaxTarget_result (query : Fin n → Fin n → PreparedBitRun (Option Nat))
    (access : Nat) (target : Fin n) (r : Nat) :
    (preparedRelaxTarget query access target r).1 =
      toTarget (fun a b => (query a b).1) target r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [preparedRelaxTarget, preparedRelaxRound_result, ih, toTarget]

theorem preparedRelaxTarget_work (query : Fin n → Fin n → PreparedBitRun (Option Nat))
    (access : Nat) (target : Fin n) (r : Nat) :
    (preparedRelaxTarget query access target r).2 =
      (targetArithmetic (fun a b => (query a b).1) target r).2 + (n * 5 + 2) * access +
        r * ((∑ u : Fin n, ∑ v : Fin n, (query u v).2) +
          n * (n * (12 * access) + (n + 6) * access) + 3 * access) := by
  induction r with
  | zero => simp [preparedRelaxTarget, targetArithmetic]
  | succ r ih =>
    simp only [preparedRelaxTarget, targetArithmetic, targetArithmetic_result,
      preparedRelaxRound_work, preparedRelaxTarget_result, ih, Nat.succ_mul]
    omega

def preparedDistances (query : Fin n → Fin n → PreparedBitRun (Option Nat))
    (access : Nat) : PreparedBitRun (Distances n) :=
  preparedRunVector fun t =>
    let row := preparedRelaxTarget query access t (n - 1)
    (row.1, row.2 + 4 * access)

theorem preparedDistances_result (query : Fin n → Fin n → PreparedBitRun (Option Nat))
    (access : Nat) :
    (preparedDistances query access).1 = distances (fun a b => (query a b).1) := by
  simp [preparedDistances, distances, preparedRelaxTarget_result]

theorem preparedDistances_work (query : Fin n → Fin n → PreparedBitRun (Option Nat))
    (access : Nat) :
    (preparedDistances query access).2 =
      (distancesArithmetic (fun a b => (query a b).1)).2 +
        n * (n - 1) * (∑ u : Fin n, ∑ v : Fin n, (query u v).2) +
        n * ((n * 5 + 2) * access + (n - 1) *
          (n * (n * (12 * access) + (n + 6) * access) + 3 * access) + 4 * access) := by
  unfold preparedDistances preparedRunVector distancesArithmetic
  simp only [Vector.get_ofFn, preparedRelaxTarget_work, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  ring

/-- Each cell consumes the result of its own measured weight query and
charges the three nested distance reads. The Boolean test's arithmetic
is charged in the same success branch as in `dagTest`. -/
def preparedDagCell (query : Fin n → Fin n → PreparedBitRun (Option Nat))
    (access : Nat) (table : Distances n) (s t u v : Fin n) : PreparedBitRun Bool :=
  let w := query u v
  let r := dagArithmetic (fun _ _ => w.1) table s t u v
  (r.1, w.2 + preparedArithmeticWork r.2 + 20 * access)

theorem preparedDagCell_result (query : Fin n → Fin n → PreparedBitRun (Option Nat))
    (access : Nat) (table : Distances n) (s t u v : Fin n) :
    (preparedDagCell query access table s t u v).1 =
      dagTest (fun a b => (query a b).1) table s t u v := by
  simp only [preparedDagCell, dagArithmetic_result]
  rfl

theorem preparedDagCell_work (query : Fin n → Fin n → PreparedBitRun (Option Nat))
    (access : Nat) (table : Distances n) (s t u v : Fin n) :
    (preparedDagCell query access table s t u v).2 =
      (query u v).2 +
        preparedArithmeticWork (dagArithmetic (fun a b => (query a b).1) table s t u v).2 +
        20 * access := rfl

variable {k : Nat}

def preparedDag (query : Fin n → Fin n → PreparedBitRun (Option Nat))
    (access : Nat) (table : Distances n) (s t : Fin k → Fin n) :
    PreparedBitRun (Vector (Vector (Vector Bool n) n) k) :=
  preparedRunVector fun i =>
    let layer := preparedRunVector fun u =>
      let row := preparedRunVector fun v => preparedDagCell query access table (s i) (t i) u v
      (row.1, row.2 + 4 * access)
    (layer.1, layer.2 + 4 * access)

theorem preparedDag_result (query : Fin n → Fin n → PreparedBitRun (Option Nat))
    (access : Nat) (table : Distances n) (s t : Fin k → Fin n) :
    (preparedDag query access table s t).1 =
      Vector.ofFn (fun i => Vector.ofFn fun u => Vector.ofFn fun v =>
        dagTest (fun a b => (query a b).1) table (s i) (t i) u v) := by
  simp [preparedDag, preparedDagCell_result]

/-- Every normalized pair repeats all the ordered-pair calls, without
caching the label's scaled weight across layers. -/
theorem preparedDag_work (query : Fin n → Fin n → PreparedBitRun (Option Nat))
    (access : Nat) (table : Distances n) (s t : Fin k → Fin n) :
    (preparedDag query access table s t).2 =
      k * (∑ u : Fin n, ∑ v : Fin n, (query u v).2) +
        (∑ i : Fin k, ∑ u : Fin n, ∑ v : Fin n,
          preparedArithmeticWork (dagArithmetic (fun a b => (query a b).1)
            table (s i) (t i) u v).2) +
        k * (n * (n * (20 * access) + 4 * access) + 4 * access) := by
  unfold preparedDag preparedRunVector
  simp only [Vector.get_ofFn, preparedDagCell_work, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  ring

def preparedPositions (access : Nat) (table : Distances n) (s t : Fin k → Fin n) :
    PreparedBitRun (Vector (Vector Int k) n) :=
  preparedRunVector fun v =>
    let row := centeredArithmetic table s t v
    (row.1, preparedArithmeticWork row.2 + (24 * k + 4) * access)

theorem preparedPositions_result (access : Nat) (table : Distances n) (s t : Fin k → Fin n) :
    (preparedPositions access table s t).1 = Vector.ofFn (centeredRow table s t) := by
  simp [preparedPositions, centeredArithmetic_result]

/-- Short circuit at the same pair as the reachability test. -/
def preparedAll {α : Type*} (p : α → PreparedBitRun Bool) (access : Nat) :
    List α → PreparedBitRun Bool
  | [] => (true, access)
  | a :: as =>
    let r := p a
    if r.1 then
      let tail := preparedAll p access as
      (tail.1, r.2 + tail.2 + 3 * access)
    else (false, r.2 + 3 * access)

theorem preparedAll_result {α : Type*} (p : α → PreparedBitRun Bool) (access : Nat)
    (as : List α) : (preparedAll p access as).1 = as.all (fun a => (p a).1) := by
  induction as with
  | nil => rfl
  | cons a as ih => cases h : (p a).1 <;> simp [preparedAll, h, ih]

theorem preparedAll_work {α : Type*} (p : α → PreparedBitRun Bool) (access : Nat)
    (as : List α) (cap : Nat) (h : ∀ a, (p a).2 ≤ cap) :
    (preparedAll p access as).2 ≤ as.length * (cap + 3 * access) + access := by
  induction as with
  | nil => simp [preparedAll]
  | cons a as ih =>
    have ha := h a
    simp only [preparedAll, List.length_cons, Nat.succ_mul]
    split <;> (simp only [Nat.succ_mul] at ih ⊢; omega)

def preparedReachability (access : Nat) (table : Distances n) (s t : Fin k → Fin n) :
    PreparedBitRun Bool :=
  let check := preparedAll (fun i => ((getDistance table (s i) (t i)).isSome, 8 * access))
    access (List.finRange k)
  (check.1, check.2 + (6 * k + 1) * access)

theorem preparedReachability_result (access : Nat) (table : Distances n) (s t : Fin k → Fin n) :
    (preparedReachability access table s t).1 = terminalReachable table s t := by
  simp [preparedReachability, preparedAll_result, terminalReachable]

theorem preparedReachability_work (access : Nat) (table : Distances n) (s t : Fin k → Fin n) :
    (preparedReachability access table s t).2 ≤ k * (17 * access) + 2 * access := by
  have h := preparedAll_work (fun i => ((getDistance table (s i) (t i)).isSome, 8 * access))
    access (List.finRange k) (8 * access) (fun _ => le_rfl)
  rw [List.length_finRange] at h
  exact (Nat.add_le_add_right h _).trans_eq (by ring)

end DSPP.Logarithmic.Preprocess
