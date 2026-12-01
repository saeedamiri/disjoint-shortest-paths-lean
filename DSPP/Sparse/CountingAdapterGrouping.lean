import DSPP.Sparse.CountingAdapterNetwork
import DSPP.Sparse.CountingAdapterNumbers
import DSPP.Sparse.CountingAdapterRun
import ExplicitCost.GroupingLemma
import ExplicitCost.GroupingNumbers
import ExplicitCost.GroupingPoly
import CountedToPadded.GenLevels
import GeneralPieces.Num.PartA
import QueryMachines.Runs

namespace DSPP.Sparse.CountingAdapter

open Groundwork Printed ExplicitCost QueryMachines

theorem countingLevel_eq_K (seed j : ℕ) : countingLevel seed j = Levels.Gen.K seed j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Levels.Gen.K, ← ih]
    unfold countingLevel
    rw [← pow_add, ← pow_mul]
    congr 1
    change 2 * _ + 6 * j + 2 * seed = (3 * j + seed + _) * 2
    omega

theorem pinnedLevel_step (seed j : ℕ) (hseed : 1 ≤ seed) :
    countingLevel seed j < countingLevel seed (j + 1) ∧
    countingLevel seed (j + 1) ≤ countingLevel seed j ^ 10 := by
  simpa only [countingLevel_eq_K] using GeneralPieces.PartA.K_lt_le seed j hseed

/-- Decode the unary level size passed by the grouping procedure. The bounded
test rejects all indices whose level is larger than this input. -/
def cliqueArgument (kf : List Unit × List Unit → Option (List Unit)) (input : CliqueInput) : CliqueInput :=
  let index := (List.range (input.1.length + 1)).find? fun j =>
    decide (kf (input.1.take j, input.1) = some input.1)
  (index.elim [] input.1.take, input.2)

theorem cliqueArgument_poly {K : ℕ → ℕ} {kf : List Unit × List Unit → Option (List Unit)}
    (hkf : CliqueLevels.ComputesLevels K kf) : PolyT (cliqueArgument kf) := by
  have hRange : PolyT (fun input : CliqueInput => List.range (input.1.length + 1)) :=
    PolyT.range ((Unary.of_length (w := Prod.fst) (by fun_prop)).add (Unary.const 1))
  have hComputer := hkf.1
  have hTest : PolyT (fun p : CliqueInput × ℕ => decide (kf (p.1.1.take p.2, p.1.1) = some p.1.1)) :=
    PolyT.decide_eq (by fun_prop) (by fun_prop)
  have hIndex := PolyT.find?
    (f := fun input j => decide (kf (input.1.take j, input.1) = some input.1)) hTest hRange
  unfold cliqueArgument
  exact PolyT.prodMk (PolyT.optionElim (f := fun input j => input.1.take j) hIndex (PolyT.const [])
    (by fun_prop)) (by fun_prop)

theorem cliqueArgument_eval {K : ℕ → ℕ} {e : ℕ → ℝ} {C₀ : ℕ}
    {kf : List Unit × List Unit → Option (List Unit)} (hl : CliqueLevels.Levels K e C₀)
    (hkf : CliqueLevels.ComputesLevels K kf) (l lam B : ℕ) :
    cliqueArgument kf (unary (K l), unary lam, unary B) = (unary l, unary lam, unary B) := by
  have hidx : l < K l + 1 := by
    induction l with
    | zero => omega
    | succ l ih => have := hl.K_lt l; omega
  have hTake (j : ℕ) (hj : j ≤ K l) : (unary (K l)).take j = unary j := by
    simp [unary, Nat.min_eq_left hj]
  have htest (j : ℕ) (hj : j ≤ K l) :
      decide (kf ((unary (K l)).take j, unary (K l)) = some (unary (K l))) = true ↔ j = l := by
    rw [hTake j hj, decide_eq_true_eq, hkf.2]
    split_ifs with h
    · simp only [Option.some.injEq]
      refine ⟨fun ht => (strictMono_nat_of_lt_succ hl.K_lt).injective ?_, congrArg (fun t => unary (K t))⟩
      simpa [unary] using congrArg List.length ht
    · simp only [false_iff]
      rintro rfl
      exact h le_rfl
  have hlidx : l ≤ K l := by omega
  have hj : ((List.range (K l + 1)).find? fun j =>
      decide (kf ((unary (K l)).take j, unary (K l)) = some (unary (K l)))) = some l := by
    rw [List.find?_range_eq_some]
    refine ⟨(htest l hlidx).2 rfl, List.mem_range.mpr hidx, fun j hj => ?_⟩
    have hne : ¬ decide (kf ((unary (K l)).take j, unary (K l)) = some (unary (K l))) = true :=
      fun h => hj.ne ((htest j (by omega)).1 h)
    cases h : decide (kf ((unary (K l)).take j, unary (K l)) = some (unary (K l))) <;> simp_all
  unfold cliqueArgument
  have hLen : (unary (K l)).length = K l := List.length_replicate
  simp only [hLen, hj, Option.elim_some, hTake l hlidx]

theorem cliqueUniform {E : QueryMachine TableQuery ℤ CliqueInput ℤ}
    {K : ℕ → ℕ} {e : ℕ → ℝ} {C₀ : ℕ}
    {kf : List Unit × List Unit → Option (List Unit)} (hl : CliqueLevels.Levels K e C₀)
    (hkf : CliqueLevels.ComputesLevels K kf)
    (hs : CliqueLevels.Solves E K e C₀) (j lam B : ℕ) (hlam : 1 ≤ lam) (hB : 1 ≤ B) :
    SolvesCliques E (cliqueArgument kf (unary (K j), unary lam, unary B)) (K j) lam B
      ⌊CliqueLevels.bound (e j) (K j) C₀ lam B⌋₊
      ⌊CliqueLevels.bound (e j) (K j) C₀ lam B⌋₊ := by
  rw [cliqueArgument_eval hl hkf]
  intro W hW
  obtain ⟨T, S, hRun, hT, hS⟩ := hs j lam B W hlam hB hW
  have hb : 0 ≤ CliqueLevels.bound (e j) (K j) C₀ lam B := by
    unfold CliqueLevels.bound
    positivity
  exact hRun.mono ((Nat.le_floor_iff hb).2 hT) ((Nat.le_floor_iff hb).2 hS)

theorem groupingLabel (K g P U : ℕ) (hK : 0 < K) :
    AppRunningTime.Lof K g ((1 : ℝ) / (↑(2 * K : ℕ) : ℝ)) P U = CountingMachine.labelBits K g P U := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have he : ((U : ℝ) + 2 * ((1 : ℝ) / (↑(2 * K : ℕ) : ℝ)) * g * P) / (K : ℝ) ^ 2 =
      ((K * U + g * P : ℕ) : ℝ) / ((K ^ 3 : ℕ) : ℝ) := by
    push_cast
    field_simp
  rw [AppRunningTime.Lof, he, ceil_nat_ratio _ _ (by positivity)]
  rfl

def groupingProgram (seed : ℕ) (E : QueryMachine TableQuery ℤ CliqueInput ℤ) :=
  groupingData E (cliqueArgument (CliqueLevels.levelsUnder seed))

theorem groupingProgram_poly (seed : ℕ) (E : QueryMachine TableQuery ℤ CliqueInput ℤ)
    (hE : E.PolyTimeSteps) : (groupingProgram seed E).PolyTimeSteps :=
  groupingPoly.2 _ E _ hE (cliqueArgument_poly (CliqueLevels.levelsAreComputed seed))

/-- Run on raw metadata. The level is bounded by the number of network nodes
before it is written in unary. Invalid metadata or an unanswered wire causes
the interpreter to return no count. -/
def execute (seed C₀ C₁ : ℕ) (E : QueryMachine TableQuery ℤ CliqueInput ℤ)
    (I : CountingMachineInput) (wire : WireProvider) : Option (ℤ × Profile) := do
  let K ← boundedCountingLevel seed I.level I.lengths.length
  let G := groupingProgram seed E
  let input := groupingInputOn K I
  let n := fuel K (inG input) (inP input) (inB input) (labelLength input)
    (bitsOut K (inG input) (inP input) (inB input)) C₀ C₁
  drive G wire n (G.init input) {}

theorem execute_value_congr (seed C₀ C₁ : ℕ) (E : QueryMachine TableQuery ℤ CliqueInput ℤ)
    (I : CountingMachineInput) {wire wire' : WireProvider} (h : ∀ q, (wire q).1 = (wire' q).1) :
    (execute seed C₀ C₁ E I wire).map Prod.fst = (execute seed C₀ C₁ E I wire').map Prod.fst := by
  unfold execute
  cases hK : boundedCountingLevel seed I.level I.lengths.length with
  | none => rfl
  | some K => exact drive_value_congr (groupingProgram seed E) h _ _ _ _

theorem exists_execute_bounds (seed C₀ : ℕ) (E : QueryMachine TableQuery ℤ CliqueInput ℤ)
    {e : ℕ → ℝ} (hl : CliqueLevels.Levels (Levels.Gen.K seed) e C₀)
    (hs : CliqueLevels.Solves E (Levels.Gen.K seed) e C₀) :
    ∃ C₁ : ℕ, ∀ (j P B queryBound : ℕ) (N : CountingNetwork (3 * countingLevel seed j ^ 8))
      (wire : WireProvider), N.Valid P B → (∀ w, (wire w).1 = N.wireAnswer w) → 1 ≤ queryBound →
      (∀ w, (N.wireAnswer w).isSome = true → (wire w).2 ≤ queryBound) →
      let K := countingLevel seed j
      let g := 3 * K ^ 8
      let lam := CountingMachine.labelBits K g P N.totalCapacity
      let width := CountingMachine.cliqueBits K g P B
      let bound := CountingMachine.cliqueBound (e j) K C₀ lam width
      ∃ p, execute seed C₀ C₁ E (.ofNetwork j P B N) wire = some (N.value, p) ∧
        (p.operations : ℝ) ≤ ((K : ℝ) ^ g + bound * (2 : ℝ) ^ (2 * (g : ℝ) * P / K) * queryBound) *
          ((g : ℝ) * (P + B)) ^ C₁ ∧
        (p.stateSize : ℝ) ≤ bound + ((g : ℝ) * (P + B) + (2 * K).size + 1) ^ (2 * C₁) ∧
        p.queryPrice ≤ queryBound := by
  obtain ⟨C₁, hC₁⟩ := groupingExplicit
  refine ⟨C₁, ?_⟩
  intro j P B queryBound N wire hv hw hq hprice
  dsimp only
  let K := countingLevel seed j
  let g := 3 * K ^ 8
  let lam := CountingMachine.labelBits K g P N.totalCapacity
  let width := CountingMachine.cliqueBits K g P B
  let bound := CountingMachine.cliqueBound (e j) K C₀ lam width
  let I := CountingMachineInput.ofNetwork j P B N
  let input := groupingInputOn K I
  let G := groupingProgram seed E
  change ∃ p, execute seed C₀ C₁ E I wire = some (N.value, p) ∧
    (p.operations : ℝ) ≤ ((K : ℝ) ^ g + bound * (2 : ℝ) ^ (2 * (g : ℝ) * P / K) * queryBound) *
      ((g : ℝ) * (P + B)) ^ C₁ ∧
    (p.stateSize : ℝ) ≤ bound + ((g : ℝ) * (P + B) + (2 * K).size + 1) ^ (2 * C₁) ∧
    p.queryPrice ≤ queryBound
  have hK : 2 ≤ K := by simpa [K, countingLevel_eq_K] using hl.K_two j
  have hK0 : 0 < K := by omega
  have hKg : K ≤ g := by
    have h := Nat.le_self_pow (by decide : 8 ≠ 0) K
    dsimp [g]
    omega
  have hg : 2 ≤ g := hK.trans hKg
  have hlab : AppRunningTime.Lof K g ((1 : ℝ) / (↑(2 * K : ℕ) : ℝ)) P (pinnedNetwork N).U = lam :=
    groupingLabel K g P N.totalCapacity hK0
  have hbpos : 1 ≤ width := by
    have h : 0 < g ^ 2 * B := Nat.mul_pos (Nat.pow_pos (by omega)) hv.positiveBitBudget
    exact (show 1 ≤ g ^ 2 * B from h).trans (Nat.le_add_left _ _)
  have hlpos : 1 ≤ lam := by
    rw [← hlab, AppRunningTime.Lof, Nat.one_le_iff_ne_zero]
    apply (Nat.ceil_pos.2 _).ne'
    have hKr : (0 : ℝ) < K := by exact_mod_cast hK0
    have hgr : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
    have hPr : (0 : ℝ) < P := by exact_mod_cast hv.positiveLengthBudget
    positivity
  have hInput : input = groupingInput 1 (2 * K) K (pinnedNetwork N) P B := groupingInputOn_network N K j P B
  have hIs := pinnedNetwork_is N hv
  have hFraction : (1 : ℕ) ≤ 2 * K := by omega
  have hgroupCase : AppRunningTime.Cases K g ((1 : ℝ) / (↑(2 * K : ℕ) : ℝ)) P (pinnedNetwork N).c :=
    Or.inl ⟨rfl, by push_cast; norm_num⟩
  have hCliques : SolvesCliques E (cliqueArgument (CliqueLevels.levelsUnder seed) (unary K, unary lam, unary width))
      K lam width ⌊bound⌋₊ ⌊bound⌋₊ := by
    simpa only [K, countingLevel_eq_K, bound, CountingMachine.cliqueBound, CliqueLevels.bound] using
      cliqueUniform hl (CliqueLevels.levelsAreComputed seed) hs j lam width hlpos hbpos
  have hWire : netOracle (pinnedNetwork N) = fun w => (wire w).1 := by
    rw [pinnedNetwork_wire]
    exact (funext hw).symm
  have hSize : size ((1 : ℕ), 2 * K) = (2 * K).size + 3 := by
    change (1 : ℕ).size + 1 + ((2 * K).size + 1) = _
    have h : (1 : ℕ).size = 1 := rfl
    omega
  let space := ⌊bound⌋₊ + (g * (P + B) + (2 * K).size + 3) ^ C₁
  have hGroup (τ : ℕ) (hτ : 1 ≤ τ) :
      ∃ T, G.Within (fun w => (wire w).1) (fun _ => τ) input T space N.value ∧
        (T : ℝ) ≤ ((K : ℝ) ^ g + (⌊bound⌋₊ : ℕ) * (2 : ℝ) ^ (2 * (g : ℝ) * P / K) * τ) *
          ((g : ℝ) * (P + B)) ^ C₁ := by
    have h := hC₁ CliqueInput E (cliqueArgument (CliqueLevels.levelsUnder seed)) 1 (2 * K) K g
      (pinnedNetwork N) P B τ ⌊bound⌋₊ ⌊bound⌋₊ hK hg (by decide) hFraction hIs hτ hgroupCase
    simp only [Nat.cast_one, hlab] at h
    change (SolvesCliques E _ K lam width ⌊bound⌋₊ ⌊bound⌋₊) → _ at h
    obtain ⟨T, hr, ht⟩ := h hCliques
    refine ⟨T, ?_, ht⟩
    rw [hWire, ← hInput, pinnedNetwork_value, hSize] at hr
    simpa [space, G, groupingProgram, Nat.add_assoc] using hr
  have hBound0 : 0 ≤ bound := by unfold bound CountingMachine.cliqueBound; positivity
  have hFloor : (⌊bound⌋₊ : ℝ) ≤ bound := Nat.floor_le hBound0
  let n := fuel K g P B lam width C₀ C₁
  obtain ⟨T₁, hOne, hT₁⟩ := hGroup 1 (by decide)
  have hFuel : T₁ ≤ n := by
    apply (Nat.cast_le (α := ℝ)).mp
    apply hT₁.trans
    simp only [Nat.cast_one, mul_one]
    apply le_trans _ (operationBudget_le_fuel (hl.e_le j) K g P B lam width C₀ C₁ (by omega))
    gcongr
  obtain ⟨T, hRun, hT⟩ := hGroup queryBound hq
  obtain ⟨p, hp, hop, hspace, hquery⟩ := drive_within hRun (hOne.mono hFuel le_rfl) hq
    (fun q a ha => by
      apply max_le hq
      apply hprice
      rw [← hw q, ha]
      rfl)
  refine ⟨p, ?_, ?_, ?_, hquery⟩
  · have hLevel : boundedCountingLevel seed I.level I.lengths.length = some K := by
      have hInputLength : I.lengths.length = g := by simp [I, CountingMachineInput.ofNetwork, g, K]
      change boundedCountingLevel seed j I.lengths.length = some K
      rw [hInputLength, boundedCountingLevel_spec, ite_eq_left hKg]
    have hL : labelLength input = lam ∧ bitsOut K g P B = width := by
      rw [hInput]
      have h := labelLengthIsL 1 (2 * K) K g (pinnedNetwork N) P B (by omega) hFraction hK0 hIs
      exact ⟨h.1.trans hlab, h.2⟩
    have hG : inG input = g := by simp [input, groupingInputOn, I, CountingMachineInput.ofNetwork, inG, unary, g, K]
    have hP : inP input = P := by rw [hInput]; exact inP_groupingInput _ _ _ _ _ _
    have hB : inB input = B := by rw [hInput]; exact inB_groupingInput _ _ _ _ _ _
    unfold execute
    rw [hLevel]
    change drive G wire (fuel K (inG input) (inP input) (inB input) (labelLength input)
      (bitsOut K (inG input) (inP input) (inB input)) C₀ C₁) (G.init input) {} = _
    rw [hG, hP, hB, hL.1, hL.2]
    exact hp
  · apply (Nat.cast_le.mpr hop).trans (hT.trans ?_)
    gcongr
  · apply (Nat.cast_le.mpr hspace).trans ?_
    have hExt := enlargedStateBound g P B K C₁ hg hv.positiveLengthBudget hv.positiveBitBudget
    have hExt' : (((g * (P + B) + ((2 * K).size + 3)) ^ C₁ : ℕ) : ℝ) ≤
        ((g : ℝ) * (P + B) + (2 * K).size + 1) ^ (2 * C₁) := by exact_mod_cast hExt
    have hCast : (space : ℝ) = (⌊bound⌋₊ : ℝ) + (((g * (P + B) + ((2 * K).size + 3)) ^ C₁ : ℕ) : ℝ) := by
      rw [← Nat.cast_add]
      simp [space, Nat.add_assoc]
    rw [hCast]
    exact add_le_add hFloor hExt'

end DSPP.Sparse.CountingAdapter
