import CountedInstance.Main
import CountedInstance.Pairs
import CountedRecursion.Main
import CountedToPadded.GenLevels
import PiecesCounted.Half
import PiecesCounted.Padded
import PiecesCounted.PaddedData
import PiecesCounted.Assume
import GeneralPieces.Main

namespace DSPP.Sparse.CountingAdapter

open Groundwork Printed ExplicitCost QueryMachines
open ClauseBound.Inst.Half

def paddedExponent (p c : ℕ) : ℕ := max (c + 1) (2 * (halfF p c).m)

def piecesExponent (p c : ℕ) : ℕ := paddedExponent p c + 1 + 2

def piecesSeed (p c : ℕ) : ℕ := paddedExponent p c + 1 + 18

def piecesProgram (p c : ℕ) : Stepped PieceQuery Ans :=
  let F := halfF p c
  PiecesCounted.assumeAlg (PiecesCounted.algOf F (GeneralPieces.valOf F) (paddedExponent p c)
    (PiecesCounted.halfShift F))

/-- The pinned clique program with the two fixed piece constants exposed as
natural parameters. Its transitions can be evaluated without its proof. -/
def cliqueProgram (p c : ℕ) : QueryMachine TableQuery ℤ CliqueInput ℤ :=
  cliqueMachine (piecesExponent p c) (piecesSeed p c) (piecesProgram p c)

noncomputable def pieceData (p c : ℕ) : PiecesCounted.Data :=
  let F := halfF p c
  PiecesCounted.trimmed (PiecesCounted.ofPadded F GeneralPieces.halfA (paddedExponent p c)
    (PiecesCounted.halfShift F))

theorem exists_piecesProgram : ∃ p c : ℕ,
    PiecesCounted.IsPieces (1 / Real.sqrt 2) (piecesExponent p c) (pieceData p c) (piecesProgram p c) ∧
    Setting (1 / Real.sqrt 2) (piecesExponent p c) (piecesSeed p c) (pieceData p c) := by
  obtain ⟨p, c, hp, hc⟩ := GeneralPieces.exists_par_half2 AppHalfPieces.pieceFacts
  let F := halfF p c
  let k := paddedExponent p c
  let shift := PiecesCounted.halfShift F
  have hP : AppRunningTime.IsPieces (1 / Real.sqrt 2) k F GeneralPieces.halfA (GeneralPieces.valOf F) :=
    GeneralPieces.of_par_realizes hp (Cert.halfF_keeps p c) half_le lt_one
      (fun lam hl => GeneralPieces.half_realizes AppHalfPieces.pieceFacts 0 hl (hc lam hl))
  have hShift : PolyT (fun u : List Unit => shift u.length) :=
    PiecesCounted.neg_half_polyT hP.time_cnt.poly
  have hSizes (lam : ℕ) (hl : 1 ≤ lam) : |shift lam| + (2 * lam) ^ k < 2 ^ (2 * lam) ^ k := by
    have hpw : 1 ≤ (2 * lam) ^ k := Nat.one_le_pow _ _ (by omega)
    have ht := PiecesCounted.half_add_lt (hP.card lam hl) hpw
    dsimp only [shift]
    rw [PiecesCounted.halfShift, abs_neg, Nat.abs_cast]
    exact_mod_cast ht
  let D := PiecesCounted.ofPadded F GeneralPieces.halfA k shift
  have hD : D.Is (1 / Real.sqrt 2) k := PiecesCounted.ofPadded_is hP hSizes
  have hD' : D.Is (1 / Real.sqrt 2) (k + 1) := hD.grow le_rfl hP.rho_lt (Nat.le_succ _)
  have hTrim : (pieceData p c).Is (1 / Real.sqrt 2) (piecesExponent p c) :=
    (PiecesCounted.trimmed_is hD').grow le_rfl hP.rho_lt (Nat.le_add_right _ _)
  have hAlg := PiecesCounted.algOf_polyT hP hShift k
  have hComputes := PiecesCounted.computes_of_answer hD (c' := k + 1) (k := k)
    le_rfl (Nat.le_succ _) le_rfl (fun _ _ h => PiecesCounted.answerOf_eq hP h)
  exact ⟨p, c, ⟨hTrim, PiecesCounted.assumeAlg_polyT hAlg,
      PiecesCounted.assume_computes hD' hComputes⟩,
    ⟨hTrim, fun lam tr i => by
      change (PiecesCounted.trimmed D).cap lam tr i ≤ 2 * lam
      rw [PiecesCounted.trimmed_cap]
      exact min_le_right _ _, by unfold piecesSeed; omega, by
      have h := Nat.lt_two_pow_self (n := piecesSeed p c)
      unfold piecesSeed piecesExponent at *
      omega⟩⟩

theorem exists_cliqueProgram : ∃ p c C₀ : ℕ, 18 ≤ piecesSeed p c ∧ 10 ≤ C₀ ∧
    (cliqueProgram p c).PolyTimeSteps ∧
    CliqueLevels.Solves (cliqueProgram p c) (Levels.Gen.K (piecesSeed p c))
      (Levels.Gen.e (1 / Real.sqrt 2) (piecesSeed p c)) C₀ := by
  obtain ⟨p, c, hPieces, hSetting⟩ := exists_piecesProgram
  obtain ⟨C₀, h⟩ := recursionSolves (piecesExponent p c)
  obtain ⟨hPoly, hSolves⟩ := h (1 / Real.sqrt 2) (piecesSeed p c) (pieceData p c)
    (piecesProgram p c) hPieces hSetting
  obtain ⟨hLevels, _, _, _⟩ := CountedInstance.thePairsMeetTheClauses
    (piecesSeed p c) (max C₀ 10) hSetting.x₀_ge (le_max_right _ _)
  exact ⟨p, c, max C₀ 10, hSetting.x₀_ge, le_max_right _ _, hPoly,
    (CliqueLevels.solvesGrowsWithTheConstant _ _ _ _ _
      (fun j => (by decide : 1 ≤ 2).trans (hLevels.K_two j)) (le_max_left _ _)).1 hSolves⟩

end DSPP.Sparse.CountingAdapter
