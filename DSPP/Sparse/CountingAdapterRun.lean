import DSPP.Sparse.SolverBackend
import QueryMachines.Kernel

namespace DSPP.Sparse.CountingAdapter

open Groundwork QueryMachines

abbrev WireProvider := CountingQuery.Wire → Option ℤ × ℕ

structure Profile where
  operations : ℕ := 0
  stateSize : ℕ := 0
  queryPrice : ℕ := 0

def price (wire : WireProvider) (q : CountingQuery.Wire) : ℕ := max 1 (wire q).2

/-- Run the query machine with only the current state and three counters. The
fuel limits the number of transitions. Each successful query is charged at
least one operation, including when its callback reports a zero price. -/
def drive {α : Type} (M : QueryMachine CountingQuery.Wire ℤ α ℤ) (wire : WireProvider) :
    ℕ → M.σ → Profile → Option (ℤ × Profile)
  | fuel, s, profile =>
    let profile := { profile with stateSize := max profile.stateSize (size s) }
    match M.out s with
    | some v => some (v, profile)
    | none =>
      match fuel with
      | 0 => none
      | remaining + 1 =>
        match M.ask s with
        | none => drive M wire remaining (M.step s)
            { profile with operations := profile.operations + 1 }
        | some q =>
          match wire q with
          | (none, _) => none
          | (some v, cost) => drive M wire remaining (M.resume s v)
              { profile with operations := profile.operations + max 1 cost
                             queryPrice := max profile.queryPrice (max 1 cost) }

theorem drive_reaches {α : Type} {M : QueryMachine CountingQuery.Wire ℤ α ℤ}
    {wire : WireProvider} {S : ℕ} {v : ℤ} {s : M.σ} {own : ℕ} {L : List CountingQuery.Wire}
    (h : M.Reaches (fun q => (wire q).1) S v s own L) (bound : ℕ)
    (hBound : ∀ q a, (wire q).1 = some a → price wire q ≤ bound) :
    ∀ (fuel : ℕ) (p : Profile), own + L.length ≤ fuel → p.stateSize ≤ S →
      p.queryPrice ≤ bound → ∃ p', drive M wire fuel s p = some (v, p') ∧
        p'.operations ≤ p.operations + own + (L.map (price wire)).sum ∧
        p'.stateSize ≤ S ∧ p'.queryPrice ≤ bound := by
  induction h with
  | @halt s own ho hs =>
    intro fuel p _ hp hpb
    exact ⟨{ p with stateSize := max p.stateSize (size s) },
      by cases fuel <;> simp [drive, ho], by simp, max_le hp hs, hpb⟩
  | @step s own L ho ha hs hr ih =>
    intro fuel p hf hp hpb
    cases fuel with
    | zero => simp at hf
    | succ remaining =>
      obtain ⟨p', hd, ht, hspace, hq⟩ := ih remaining
        { p with stateSize := max p.stateSize (size s), operations := p.operations + 1 }
        (by omega) (max_le hp hs) hpb
      exact ⟨p', by simpa [drive, ho, ha] using hd, by dsimp at ht; omega, hspace, hq⟩
  | @query s own L q a ho ha hAnswer hs hr ih =>
    intro fuel p hf hp hpb
    cases fuel with
    | zero => simp at hf
    | succ remaining =>
      have hq := hBound _ _ hAnswer
      obtain ⟨p', hd, ht, hspace, hprice⟩ := ih remaining
        { p with stateSize := max p.stateSize (size s), operations := p.operations + price wire q
                 queryPrice := max p.queryPrice (price wire q) }
        (by simp only [List.length_cons] at hf; omega) (max_le hp hs) (max_le hpb hq)
      refine ⟨p', ?_, ?_, hspace, hprice⟩
      · rcases hw : wire q with ⟨answer, cost⟩
        simp only [hw, Prod.fst] at hAnswer
        subst answer
        simpa [drive, ho, ha, price, hw] using hd
      · simp only [List.map_cons, List.sum_cons]
        dsimp at ht
        omega

theorem drive_within {α : Type} {M : QueryMachine CountingQuery.Wire ℤ α ℤ}
    {wire : WireProvider} {input : α} {T S bound fuel : ℕ} {v : ℤ}
    (h : M.Within (fun q => (wire q).1) (fun _ => bound) input T S v)
    (hfuel : M.Within (fun q => (wire q).1) QueryMachine.unitCost input fuel S v)
    (hPositive : 1 ≤ bound)
    (hBound : ∀ q a, (wire q).1 = some a → price wire q ≤ bound) :
    ∃ p, drive M wire fuel (M.init input) {} = some (v, p) ∧
      p.operations ≤ T ∧ p.stateSize ≤ S ∧ p.queryPrice ≤ bound := by
  obtain ⟨own, L, hRun, hTime⟩ := h
  obtain ⟨fuelOwn, fuelL, hFuelRun, hFuelCost⟩ := hfuel
  have hLength : fuelOwn + fuelL.length ≤ fuel := by
    simpa [QueryMachine.unitCost, List.map_const', List.sum_replicate_nat] using hFuelCost
  obtain ⟨p, hp, _, hs, hb⟩ := drive_reaches hFuelRun bound hBound fuel {} hLength
    (Nat.zero_le _) (Nat.zero_le _)
  have hEnough : own + L.length ≤ T := by
    have hsum : L.length ≤ (L.map (fun _ => bound)).sum := by
      induction L with
      | nil => simp
      | cons q L ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        omega
    omega
  have hsum : (L.map (price wire)).sum ≤ (L.map (fun _ => bound)).sum := by
    induction hRun with
    | halt => simp
    | step _ _ _ _ ih => exact ih
    | query _ _ hv _ _ ih => exact Nat.add_le_add (hBound _ _ hv) ih
  obtain ⟨p', hp', ht', _, _⟩ := drive_reaches hRun bound hBound T {} hEnough
    (Nat.zero_le _) (Nat.zero_le _)
  exact ⟨p, hp, by
    have heq : p = p' := by
      -- A halt is independent of surplus fuel. Both runs follow the same transitions.
      have stable : ∀ (i j : ℕ) (s : M.σ) (d : Profile) (x y : ℤ × Profile),
          drive M wire i s d = some x → drive M wire j s d = some y → x = y := by
        intro i
        induction i with
        | zero =>
          intro j s d x y hx hy
          cases j <;> cases ho : M.out s <;> simp_all [drive]
        | succ i ih =>
          intro j s d x y hx hy
          cases j with
          | zero => cases ho : M.out s <;> simp_all [drive]
          | succ j =>
            cases ho : M.out s with
            | some z => simp_all [drive]
            | none =>
              cases ha : M.ask s with
              | none => exact ih j _ _ x y (by simpa [drive, ho, ha] using hx)
                  (by simpa [drive, ho, ha] using hy)
              | some q =>
                rcases hw : wire q with ⟨a, c⟩
                cases a with
                | none => simp [drive, ho, ha, hw] at hx
                | some a => exact ih j _ _ x y (by simpa [drive, ho, ha, hw] using hx)
                    (by simpa [drive, ho, ha, hw] using hy)
      exact congrArg Prod.snd (stable fuel T _ {} _ _ hp hp')
    rw [heq]
    dsimp at ht'
    omega, hs, hb⟩

/-- Pricing can change the counters but it does not change any query, state
transition, fuel decision, or returned value. -/
theorem drive_value_congr {α : Type} (M : QueryMachine CountingQuery.Wire ℤ α ℤ)
    {wire wire' : WireProvider} (h : ∀ q, (wire q).1 = (wire' q).1) (fuel : ℕ) (s : M.σ)
    (p p' : Profile) : (drive M wire fuel s p).map Prod.fst = (drive M wire' fuel s p').map Prod.fst := by
  induction fuel generalizing s p p' with
  | zero => cases ho : M.out s <;> simp [drive, ho]
  | succ fuel ih =>
    cases ho : M.out s with
    | some v => simp [drive, ho]
    | none =>
      cases ha : M.ask s with
      | none => simpa [drive, ho, ha] using ih (M.step s) _ _
      | some q =>
        rcases hq : wire q with ⟨answer, cost⟩
        rcases hq' : wire' q with ⟨answer', cost'⟩
        have he : answer = answer' := by simpa [hq, hq'] using h q
        subst answer'
        cases answer with
        | none => simp [drive, ho, ha, hq, hq']
        | some a => simpa [drive, ho, ha, hq, hq'] using ih (M.resume s a) _ _

end DSPP.Sparse.CountingAdapter
