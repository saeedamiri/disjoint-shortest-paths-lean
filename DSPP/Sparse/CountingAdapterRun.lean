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
        simp only [hw] at hAnswer
        subst answer
        simpa [drive, ho, ha, price, hw] using hd
      · simp only [List.map_cons, List.sum_cons]
        dsimp at ht
        omega

private theorem reaches_price_sum {α : Type} {M : QueryMachine CountingQuery.Wire ℤ α ℤ}
    {wire : WireProvider} {S : ℕ} {v : ℤ} {s : M.σ} {own : ℕ} {L : List CountingQuery.Wire}
    (h : M.Reaches (fun q => (wire q).1) S v s own L) (bound : ℕ)
    (hBound : ∀ q a, (wire q).1 = some a → price wire q ≤ bound) :
    (L.map (price wire)).sum ≤ (L.map (fun _ => bound)).sum := by
  induction h with
  | halt => simp
  | step _ _ _ _ ih => exact ih
  | query _ _ hv _ _ ih => exact Nat.add_le_add (hBound _ _ hv) ih

/-- A successful native run determines a trace with the same prices and peak
state size. The list exists in the proof and is erased from the execution. -/
theorem drive_trace {α : Type} (M : QueryMachine CountingQuery.Wire ℤ α ℤ)
    (wire : WireProvider) (fuel : ℕ) (s : M.σ) (p : Profile) (v : ℤ) (result : Profile)
    (h : drive M wire fuel s p = some (v, result)) :
    ∃ own L, M.Reaches (fun q => (wire q).1) result.stateSize v s own L ∧
      result.operations = p.operations + own + (L.map (price wire)).sum ∧
      p.stateSize ≤ result.stateSize := by
  induction fuel generalizing s p with
  | zero =>
    cases ho : M.out s with
    | none => simp [drive, ho] at h
    | some b =>
      simp [drive, ho] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨0, [], .halt ho (le_max_right _ _), by simp, le_max_left _ _⟩
  | succ fuel ih =>
    cases ho : M.out s with
    | some b =>
      simp [drive, ho] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨0, [], .halt ho (le_max_right _ _), by simp, le_max_left _ _⟩
    | none =>
      cases ha : M.ask s with
      | none =>
        obtain ⟨own, L, hr, hc, hS⟩ := ih (M.step s)
          { p with stateSize := max p.stateSize (size s), operations := p.operations + 1 }
          (by simpa [drive, ho, ha] using h)
        exact ⟨own + 1, L, .step ho ha ((le_max_right _ _).trans hS) hr,
          by dsimp at hc; omega, (le_max_left _ _).trans hS⟩
      | some q =>
        rcases hw : wire q with ⟨answer, cost⟩
        cases answer with
        | none => simp [drive, ho, ha, hw] at h
        | some a =>
          obtain ⟨own, L, hr, hc, hS⟩ := ih (M.resume s a)
            { p with stateSize := max p.stateSize (size s), operations := p.operations + price wire q
                     queryPrice := max p.queryPrice (price wire q) }
            (by simpa [drive, ho, ha, hw, price] using h)
          refine ⟨own, q :: L, .query ho ha (by simp [hw]) ((le_max_right _ _).trans hS) hr,
            ?_, (le_max_left _ _).trans hS⟩
          simp only [List.map_cons, List.sum_cons]
          dsimp at hc
          omega

private theorem sum_const (L : List CountingQuery.Wire) (bound : ℕ) :
    (L.map (fun _ => bound)).sum = L.length * bound := by
  rw [List.map_const', List.sum_replicate_nat]

/-- Surplus fuel does not change the result of a successful run. -/
private theorem drive_success_unique {α : Type} (M : QueryMachine CountingQuery.Wire ℤ α ℤ)
    (wire : WireProvider) (i j : ℕ) (s : M.σ) (d : Profile) (x y : ℤ × Profile)
    (hx : drive M wire i s d = some x) (hy : drive M wire j s d = some y) : x = y := by
  induction i generalizing j s d with
  | zero => cases j <;> cases ho : M.out s <;> simp_all [drive]
  | succ i ih =>
    cases j with
    | zero => cases ho : M.out s <;> simp_all [drive]
    | succ j =>
      cases ho : M.out s with
      | some z => simp_all [drive]
      | none =>
        cases ha : M.ask s with
        | none =>
          apply ih j (M.step s)
          · simpa [drive, ho, ha] using hx
          · simpa [drive, ho, ha] using hy
        | some q =>
          rcases hw : wire q with ⟨a, c⟩
          cases a with
          | none => simp [drive, ho, ha, hw] at hx
          | some a =>
            apply ih j (M.resume s a)
            · simpa [drive, ho, ha, hw] using hx
            · simpa [drive, ho, ha, hw] using hy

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
    change fuelOwn + (fuelL.map (fun _ => 1)).sum ≤ fuel at hFuelCost
    rwa [sum_const, Nat.mul_one] at hFuelCost
  obtain ⟨p, hp, _, hs, hb⟩ := drive_reaches hFuelRun bound hBound fuel {} hLength
    (Nat.zero_le _) (Nat.zero_le _)
  have hEnough : own + L.length ≤ T := by
    have hsum := Nat.mul_le_mul_left L.length hPositive
    rw [sum_const] at hTime
    rw [Nat.mul_one] at hsum
    omega
  have hsum := reaches_price_sum hRun bound hBound
  obtain ⟨p', hp', ht', _, _⟩ := drive_reaches hRun bound hBound T {} hEnough
    (Nat.zero_le _) (Nat.zero_le _)
  have heq : p = p' := congrArg Prod.snd (drive_success_unique M wire fuel T _ {} _ _ hp hp')
  have hOperations : p.operations ≤ T := by
    rw [heq]
    change p'.operations ≤ 0 + own + (L.map (price wire)).sum at ht'
    omega
  exact ⟨p, hp, hOperations, hs, hb⟩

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
