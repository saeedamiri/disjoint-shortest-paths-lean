import ToTuring.Machine.Host
import ToTuring.Closure.Cases

namespace DSPP.Sparse.CountingAdapter

open Groundwork Groundwork.TM

def haltBit {α : Type} (R : Stepped α ℤ) (s : R.σ) : Option Bool :=
  (R.out s).map (fun _ => true)

private theorem stepped_size {α : Type} {R : Stepped α ℤ} {S t : ℕ} {a : ℤ} {s : R.σ}
    (h : R.Reaches S a s t) : size s ≤ S := by
  cases h with
  | halt _ hs => exact hs
  | step _ hs _ => exact hs

private theorem tapeLook {α : Type} {R : Stepped α ℤ} [Enc R.σ] {P : Fr} {f : R.σ → Option Bool}
    {cost : ℕ → ℕ} (h : ∀ s M A B N, P.Within (st (wd s ++ M) A B N) (cost (len s))
      (st (wd (f s) ++ M) A B N)) (s : R.σ) :
    (Host.look P).Within (st (wd s ++ []) [] [] []) (3 * len s + 3 + cost (len s))
      (st (wd (f s) ++ (wd s ++ [])) [] [] []) :=
  (dupF_within (Enc.toV s) [] [] [] []).seq (h s _ [] [] [])

/-- Use the finite alphabet host's loop for integer results. Its Boolean stack
records only termination. The final state still contains the exact integer. -/
theorem integerLoop_within {α : Type} (R : Stepped α ℤ) [Enc R.σ] (step check : Fr)
    (sCost cCost : ℕ → ℕ) (hsMon : Monotone sCost) (hcMon : Monotone cCost)
    (hStep : ∀ (s : R.σ) M A B N, step.Within (st (wd s ++ M) A B N) (sCost (len s))
      (st (wd (R.step s) ++ M) A B N))
    (hCheck : ∀ (s : R.σ) M A B N, check.Within (st (wd s ++ M) A B N) (cCost (len s))
      (st (wd (haltBit R s) ++ M) A B N))
    {S L t : ℕ} {s : R.σ} {a : ℤ} (hWord : ∀ u : R.σ, size u ≤ S → len u ≤ L)
    (h : R.Reaches S a s t) :
    ∃ final : R.σ, R.out final = some a ∧ size final ≤ S ∧
      (Host.mainLoop step check).Within (withIO [] (st (wd (haltBit R s) ++ (wd s ++ [])) [] [] []))
        (t * (1 + sCost L + (3 * L + 3 + cCost L)) + 1)
        (withIO [true] (st (wd final ++ []) [] [] [])) := by
  let perStep := 1 + sCost L + (3 * L + 3 + cCost L)
  induction h with
  | @halt s t hOut hSize =>
    have hBit : haltBit R s = some true := by simp [haltBit, hOut]
    refine ⟨s, hOut, hSize, 1, by omega, ?_⟩
    rw [hBit]
    exact Frag.loop_runs_exit (Host.chkQ_some _ _ _ _ _ true)
  | @step s t hOut hSize hRest ih =>
    obtain ⟨final, hValue, hFinalSize, rest, hRestCost, hRestRun⟩ := ih
    have hNextWord := hWord _ (stepped_size hRest)
    have hStepCost := hsMon (hWord s hSize)
    have hCheckCost := hcMon hNextWord
    have hBody := Host.within_io ((hStep s [] [] [] []).seq
      (tapeLook (R := R) hCheck (R.step s))) []
    obtain ⟨body, hBodyCost, hBodyRun⟩ := hBody
    have hBit : haltBit R s = none := by simp [haltBit, hOut]
    refine ⟨final, hValue, hFinalSize, 1 + body + rest, ?_, ?_⟩
    · have hAdd : (t + 1) * perStep = t * perStep + perStep := Nat.succ_mul _ _
      change rest ≤ t * perStep + 1 at hRestCost
      change 1 + body + rest ≤ (t + 1) * perStep + 1
      rw [hAdd]
      dsimp [perStep]
      dsimp [perStep] at hRestCost
      omega
    · rw [hBit]
      exact Frag.loop_runs_iter (Host.chkQ_none _ _ _ _ _) hBodyRun hRestRun

/-- Start on the encoded input and finish on the encoded signed result. The
five stacks use the host's finite alphabets and retain its termination bit. -/
theorem integerTape_within {α : Type} [Enc α] (R : Stepped α ℤ) [Enc R.σ]
    (init step check output : Fr) (iCost sCost cCost oCost : ℕ → ℕ)
    (hsMon : Monotone sCost) (hcMon : Monotone cCost) (hoMon : Monotone oCost)
    (hInit : ∀ (x : α) M A B N, init.Within (st (wd x ++ M) A B N) (iCost (len x))
      (st (wd (R.init x) ++ M) A B N))
    (hStep : ∀ (s : R.σ) M A B N, step.Within (st (wd s ++ M) A B N) (sCost (len s))
      (st (wd (R.step s) ++ M) A B N))
    (hCheck : ∀ (s : R.σ) M A B N, check.Within (st (wd s ++ M) A B N) (cCost (len s))
      (st (wd (haltBit R s) ++ M) A B N))
    (hOutput : ∀ (s : R.σ) M A B N, output.Within (st (wd s ++ M) A B N) (oCost (len s))
      (st (wd (R.out s) ++ M) A B N))
    {T S L : ℕ} (hWord : ∀ s : R.σ, size s ≤ S → len s ≤ L)
    (x : α) (a : ℤ) (hRun : R.Runs x T S a) :
    (((init.seq (Host.look check)).io.seq (Host.mainLoop step check)).seq output.io).Within
      (withIO [] (st (wd x ++ []) [] [] []))
      (iCost (len x) + (3 * L + 3 + cCost L) +
        (T * (1 + sCost L + (3 * L + 3 + cCost L)) + 1) + oCost L)
      (withIO [true] (st (wd (some a : Option ℤ) ++ []) [] [] [])) := by
  have hStart := Host.within_io ((hInit x [] [] [] []).seq (tapeLook (R := R) hCheck (R.init x))) []
  obtain ⟨final, hValue, hFinalSize, hLoop⟩ := integerLoop_within R step check sCost cCost hsMon hcMon
    hStep hCheck hWord hRun
  have hEnd := Host.within_io (hOutput final [] [] [] []) [true]
  rw [hValue] at hEnd
  have hInitWord := hWord _ (stepped_size hRun)
  have hInitCost := hcMon hInitWord
  have hOutCost := hoMon (hWord final hFinalSize)
  exact ((hStart.seq hLoop).seq hEnd).mono (by omega)

/-- One finite host for all encoded inputs of the stepped integer program.
The polynomial overhead depends on the state space used by the run. -/
theorem exists_integerTape {α : Type} [Enc α] (R : Stepped α ℤ) [IsPolyT R] :
    ∃ (program : Host.FrIO) (degree : ℕ), ∀ (input : α) (a : ℤ) (T S : ℕ),
      R.Runs input T S a →
      program.Within (withIO [] (st (wd input ++ []) [] [] []))
        (degree * (T + 1) * (len input + S + 1) ^ degree)
        (withIO [true] (st (wd (some a : Option ℤ) ++ []) [] [] [])) := by
  have hCheck : PolyT (haltBit R) := by
    refine (PolyT.optionElim (f := fun _ _ => some true) (IsPolyT.out (M := R)) (PolyT.const (none : Option Bool))
      (PolyT.const (some true))).congr ?_
    intro s
    cases h : R.out s <;> simp [haltBit, h]
  obtain ⟨init, iCost, pi, iMono, hi, _⟩ := (IsPolyT.init (M := R)).elim
  obtain ⟨step, sCost, ps, sMono, hs, _⟩ := (IsPolyT.step (M := R)).elim
  obtain ⟨check, cCost, pc, cMono, hc, _⟩ := hCheck.elim
  obtain ⟨output, oCost, po, oMono, ho, _⟩ := (IsPolyT.out (M := R)).elim
  let stateWords := fun n : ℕ => 7 * n
  let inspect := fun n : ℕ => 3 * stateWords n + 3 + cCost (stateWords n)
  let perStep := fun n : ℕ => 1 + sCost (stateWords n) + inspect n
  let total := fun n : ℕ => iCost n + inspect n + perStep n + 1 + oCost (stateWords n)
  have pState : PB stateWords := (PB.const 7).mul PB.id'
  have pInspect : PB inspect := (((PB.const 3).mul pState).add (PB.const 3)).add (pc.comp pState)
  have pStep : PB perStep := ((PB.const 1).add (ps.comp pState)).add pInspect
  have pTotal : PB total := (((pi.add pInspect).add pStep).add (PB.const 1)).add (po.comp pState)
  obtain ⟨d, hd⟩ := pTotal
  let program := (((init.seq (Host.look check)).io.seq (Host.mainLoop step check)).seq output.io)
  refine ⟨program, d, fun input a T S hRun => ?_⟩
  have hWord (s : R.σ) (hs : size s ≤ S) : len s ≤ 7 * S := by
    have h := (Carried.le s).trans (Nat.mul_le_mul_left 7 hs)
    omega
  have hTape := integerTape_within R init step check output iCost sCost cCost oCost sMono cMono oMono
    hi hs hc ho hWord input a hRun
  apply hTape.mono
  let n := len input + S
  have hInput : len input ≤ n := by dsimp [n]; omega
  have hSize : 7 * S ≤ stateWords n := by dsimp [stateWords, n]; omega
  have hInspect : 3 * (7 * S) + 3 + cCost (7 * S) ≤ inspect n := by
    have hCheck := cMono hSize
    dsimp only [inspect]
    omega
  have hLoop : T * (1 + sCost (7 * S) + (3 * (7 * S) + 3 + cCost (7 * S))) ≤ T * perStep n := by
    have hStep := sMono hSize
    apply Nat.mul_le_mul_left
    dsimp only [perStep]
    omega
  have hInit := iMono hInput
  have hOut := oMono hSize
  have hLe : perStep n ≤ total n := by dsimp [total]; omega
  calc
    _ ≤ T * perStep n + total n := by dsimp [total]; omega
    _ ≤ T * total n + total n := Nat.add_le_add_right (Nat.mul_le_mul_left _ hLe) _
    _ = (T + 1) * total n := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ (T + 1) * (d * (n + 1) ^ d) := Nat.mul_le_mul_left _ (hd n)
    _ = _ := by dsimp [n]; ring

end DSPP.Sparse.CountingAdapter
