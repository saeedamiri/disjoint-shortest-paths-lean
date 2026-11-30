import DSPP.Logarithmic.TableEnumeration

open scoped List

namespace DSPP.Logarithmic
namespace Sweep

variable {p : Nat} {V : Type*} [DecidableEq V]

/-- A stored representative consists of one reverse trajectory per demand. -/
abbrev History (p : Nat) (V : Type*) := Fin p → List V

/-- The continuation depends only on these last vertices. -/
def position (h : History p V) : Fin p → Option V := fun j => (h j).head?

def key (h : History p V) : List (Option V) := List.ofFn (position h)

omit [DecidableEq V] in
theorem key_eq_iff {h h' : History p V} : key h = key h' ↔ position h = position h' := by
  constructor
  · intro he
    exact List.ofFn_injective (show List.ofFn (position h) = List.ofFn (position h') from he)
  · exact congrArg List.ofFn

variable (E : Fin p → V → V → Bool) (a b : Fin p → V)

/-- One vertex can start one path, extend one unfinished path, or be skipped. -/
def canUse (j : Fin p) (v : V) : Option V → Bool
  | none => decide (v = a j)
  | some u => decide (u ≠ b j) && E j u v

def push (h : History p V) (j : Fin p) (v : V) : History p V :=
  Function.update h j (v :: h j)

def moves (v : V) (h : History p V) : List (History p V) :=
  h :: (List.finRange p).filterMap fun j =>
    if canUse E a b j v (position h j) then some (push h j v) else none

theorem mem_moves {v : V} {h h' : History p V} :
    h' ∈ moves E a b v h ↔
      h' = h ∨ ∃ j, canUse E a b j v (position h j) = true ∧ h' = push h j v := by
  simp only [moves, List.mem_cons, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro (he | ⟨j, hj⟩)
    · exact .inl he
    · by_cases hu : canUse E a b j v (position h j) = true
      · simp [hu] at hj
        exact .inr ⟨j, hu, hj.symm⟩
      · simp [hu] at hj
  · rintro (he | ⟨j, hj, rfl⟩)
    · exact .inl he
    · exact .inr ⟨j, by simp [hj]⟩

theorem length_moves (v : V) (h : History p V) :
    (moves E a b v h).length ≤ p + 1 := by
  simpa [moves] using List.length_filterMap_le
    (l := List.finRange p)
    (f := fun j => if canUse E a b j v (position h j) then some (push h j v) else none)

def step (v : V) (states : List (History p V)) : List (History p V) :=
  dedupOn key (states.flatMap (moves E a b v))

def sweepFrom : List V → List (History p V) → List (History p V)
  | [], states => states
  | v :: scan, states => sweepFrom scan (step E a b v states)

def finished (h : History p V) : Bool :=
  (List.finRange p).all fun j => decide (position h j = some (b j))

def solve (scan : List V) : Option (History p V) :=
  ((sweepFrom E a b scan [fun _ => []]).find? (finished b)).map (fun h j => (h j).reverse)

theorem finished_spec {h : History p V} :
    finished b h = true ↔ ∀ j, position h j = some (b j) := by
  simp [finished, List.all_eq_true]

/-- A reachable representative contains disjoint valid prefixes. Remaining vertices have
never appeared in any of the stored trajectories. -/
def Valid (allowed : V → Prop) (remaining : List V) (h : History p V) : Prop :=
  (∀ j, (h j).IsChain fun u v => E j v u = true) ∧
  (∀ j, h j ≠ [] → (h j).getLast? = some (a j)) ∧
  (∀ j, (h j).Nodup) ∧
  (∀ j v, v ∈ h j → allowed v ∧ v ∉ remaining) ∧
  ∀ i j, i ≠ j → ∀ v ∈ h i, v ∉ h j

omit [DecidableEq V] in
theorem valid_empty (allowed : V → Prop) (remaining : List V) :
    Valid E a allowed remaining (fun _ => []) := by
  simp [Valid]

omit [DecidableEq V] in
theorem valid_remove {allowed : V → Prop} {v : V} {scan : List V} {h : History p V}
    (hvalid : Valid E a allowed (v :: scan) h) : Valid E a allowed scan h :=
  ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1,
    (fun j w hw => ⟨(hvalid.2.2.2.1 j w hw).1,
      fun hs => (hvalid.2.2.2.1 j w hw).2 (List.mem_cons_of_mem _ hs)⟩),
    hvalid.2.2.2.2⟩

theorem valid_push {allowed : V → Prop} {v : V} {scan : List V} {h : History p V}
    (hvalid : Valid E a allowed (v :: scan) h) (hv : allowed v) (hscan : v ∉ scan)
    {j : Fin p} (huse : canUse E a b j v (position h j) = true) :
    Valid E a allowed scan (push h j v) := by
  have hfree (i : Fin p) : v ∉ h i := fun hm => (hvalid.2.2.2.1 i v hm).2 (by simp)
  obtain ⟨hc, ha, hd, hm, hs⟩ := valid_remove E a hvalid
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = j
    · subst i
      simp only [push, Function.update_self]
      cases hj : h j with
      | nil => simp
      | cons u t =>
        simp only [position, hj, List.head?_cons, canUse, Bool.and_eq_true] at huse
        exact List.isChain_cons_cons.mpr ⟨huse.2, by simpa [hj] using hc j⟩
    · simpa [push, Function.update_of_ne hi] using hc i
  · intro i hn
    by_cases hi : i = j
    · subst i
      simp only [push, Function.update_self]
      cases hj : h j with
      | nil =>
        simp only [position, hj, List.head?_nil, canUse, decide_eq_true_eq] at huse
        simp [huse]
      | cons u t =>
        rw [List.getLast?_cons_cons]
        simpa [hj] using ha j (by simp [hj])
    · exact (fun f => by simpa [push, Function.update_of_ne hi] using f)
        (ha i (by simpa [push, Function.update_of_ne hi] using hn))
  · intro i
    by_cases hi : i = j
    · subst i; simpa [push] using And.intro (hfree j) (hd j)
    · simpa [push, Function.update_of_ne hi] using hd i
  · intro i w hw
    by_cases hi : i = j
    · subst i
      simp only [push, Function.update_self, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact ⟨hv, hscan⟩
      · exact hm j w hw
    · exact hm i w (by simpa [push, Function.update_of_ne hi] using hw)
  · intro i i' hne w hw hw'
    by_cases hi : i = j
    · subst i
      have hi' : i' ≠ j := Ne.symm hne
      simp only [push, Function.update_self, Function.update_of_ne hi', List.mem_cons] at hw hw'
      rcases hw with rfl | hw
      · exact hfree i' hw'
      · exact hs j i' hne w hw hw'
    · by_cases hi' : i' = j
      · subst i'
        simp only [push, Function.update_self, Function.update_of_ne hi, List.mem_cons] at hw hw'
        rcases hw' with rfl | hw'
        · exact hfree i hw
        · exact hs i j hne w hw hw'
      · simp only [push, Function.update_of_ne hi, Function.update_of_ne hi'] at hw hw'
        exact hs i i' hne w hw hw'

theorem valid_sweepFrom {allowed : V → Prop} {scan : List V} {states : List (History p V)}
    (hscan : scan.Nodup) (hall : ∀ v ∈ scan, allowed v)
    (hs : ∀ h ∈ states, Valid E a allowed scan h) :
    ∀ h ∈ sweepFrom E a b scan states, Valid E a allowed [] h := by
  induction scan generalizing states with
  | nil => exact hs
  | cons v scan ih =>
    intro h hh
    apply ih hscan.of_cons (fun w hw => hall w (List.mem_cons_of_mem _ hw)) _ h hh
    intro t ht
    obtain ⟨s, hs', ht'⟩ := List.mem_flatMap.mp ((dedupOn_sublist key _).subset ht)
    rcases (mem_moves E a b).mp ht' with he | ⟨j, hj, he⟩
    · rw [he]
      exact valid_remove E a (hs s hs')
    · rw [he]
      exact valid_push E a b (hs s hs') (hall v (by simp)) (List.nodup_cons.mp hscan).1 hj

/-- A complete feasible family for this common ordered scan. -/
def Complete (P : History p V) : Prop :=
  (∀ j, (P j).head? = some (a j) ∧ (P j).getLast? = some (b j) ∧
    (P j).Nodup ∧ (P j).IsChain (fun u v => E j u v = true)) ∧
  ∀ i j, i ≠ j → ∀ v ∈ P i, v ∉ P j

theorem solve_sound {allowed : V → Prop} {scan : List V} {P : History p V}
    (hscan : scan.Nodup) (hall : ∀ v ∈ scan, allowed v)
    (hSolve : solve E a b scan = some P) :
    Complete E a b P ∧ ∀ j v, v ∈ P j → allowed v := by
  obtain ⟨h, hh, rfl⟩ := Option.map_eq_some_iff.mp hSolve
  have hf := finished_spec b |>.mp (List.find?_some hh)
  obtain ⟨hc, ha, hn, hm, hd⟩ := valid_sweepFrom E a b hscan hall
    (by simp [valid_empty]) h (List.mem_of_find?_eq_some hh)
  refine ⟨⟨fun j => ?_, fun i j hne v hv hv' => ?_⟩, fun j v hv => ?_⟩
  · refine ⟨?_, ?_, (List.nodup_reverse).2 (hn j), ?_⟩
    · rw [List.head?_reverse]
      exact ha j (by intro he; simpa [position, he] using hf j)
    · simpa [List.getLast?_reverse, position] using hf j
    · exact List.isChain_reverse.mpr (hc j)
  · exact hd i j hne v (List.mem_reverse.mp hv) (List.mem_reverse.mp hv')
  · exact (hm j v (List.mem_reverse.mp hv)).1

omit [DecidableEq V] in
theorem position_push {h h' : History p V} (he : position h = position h') (j : Fin p) (v : V) :
    position (push h j v) = position (push h' j v) := by
  funext i
  by_cases hi : i = j
  · subst i; simp [position, push]
  · simpa only [position, push, Function.update_of_ne hi] using congrFun he i

theorem step_rep {v : V} {states : List (History p V)} {h h' : History p V}
    (hh : ∃ t ∈ states, position t = position h) (hm : h' ∈ moves E a b v h) :
    ∃ t ∈ step E a b v states, position t = position h' := by
  obtain ⟨s, hs, he⟩ := hh
  have hp : ∃ s' ∈ moves E a b v s, position s' = position h' := by
    rcases (mem_moves E a b).mp hm with rfl | ⟨j, hj, rfl⟩
    · exact ⟨s, by simp [moves], he⟩
    · refine ⟨push s j v, (mem_moves E a b).mpr (.inr ⟨j, ?_, rfl⟩), position_push he j v⟩
      rwa [he]
  obtain ⟨s', hs', he'⟩ := hp
  have hkey : key h' ∈ (step E a b v states).map key := by
    apply (mem_map_dedupOn key _ _).2
    exact List.mem_map.mpr ⟨s', List.mem_flatMap.mpr ⟨s, hs, hs'⟩, key_eq_iff.mpr he'⟩
  obtain ⟨t, ht, ht'⟩ := List.mem_map.mp hkey
  exact ⟨t, ht, key_eq_iff.mp ht'⟩

private theorem use_of_next {P h T : History p V} (hP : Complete E a b P)
    (hdecomp : ∀ j, P j = (h j).reverse ++ T j) {j : Fin p} {v : V} {tail : List V}
    (hT : T j = v :: tail) : canUse E a b j v (position h j) = true := by
  obtain ⟨ha, hb, hn, hc⟩ := hP.1 j
  rw [hdecomp j, hT] at ha hb hn hc
  cases hh : h j with
  | nil =>
    simp only [hh, List.reverse_nil, List.nil_append, List.head?_cons, Option.some.injEq] at ha
    simp [position, hh, canUse, ha]
  | cons u us =>
    have hlast : ((h j).reverse).getLast? = some u := by simp [List.getLast?_reverse, hh]
    have hlastT : (v :: tail).getLast? = some (b j) := by simpa using hb
    have hu : u ∈ (h j).reverse := by simp [hh]
    have hbT : b j ∈ v :: tail := List.mem_of_getLast? hlastT
    have hne : u ≠ b j := fun he => (List.nodup_append.mp hn).2.2 u hu (b j) hbT he
    have hed : E j u v = true :=
      (List.isChain_append.mp hc).2.2 u (by simp [hlast]) v (by simp)
    simp [position, hh, canUse, hne, hed]

omit [DecidableEq V] in
private theorem sublist_drop {v : V} {vs t : List V} (h : t <+ v :: vs)
    (hn : t.head? ≠ some v) : t <+ vs := by
  cases h with
  | cons _ hs => exact hs
  | cons_cons _ hs => exact (hn rfl).elim

theorem sweep_reaches {P : History p V} (hP : Complete E a b P) {scan : List V}
    (hscan : scan.Nodup) {h T : History p V} {states : List (History p V)}
    (hdecomp : ∀ j, P j = (h j).reverse ++ T j) (hsub : ∀ j, T j <+ scan)
    (hh : ∃ t ∈ states, position t = position h) :
    ∃ t ∈ sweepFrom E a b scan states, finished b t = true := by
  induction scan generalizing h T states with
  | nil =>
    obtain ⟨t, ht, he⟩ := hh
    refine ⟨t, ht, (finished_spec b).mpr fun j => ?_⟩
    have hnil := List.sublist_nil.mp (hsub j)
    have hlast := (hP.1 j).2.1
    rw [hdecomp j, hnil, List.append_nil, List.getLast?_reverse] at hlast
    rw [he]
    exact hlast
  | cons v scan ih =>
    by_cases hv : ∃ j, (T j).head? = some v
    · obtain ⟨j, hj⟩ := hv
      obtain ⟨tail, hT⟩ : ∃ tail, T j = v :: tail := by
        cases ht : T j with
        | nil => simp [ht] at hj
        | cons u tail =>
          simp only [ht, List.head?_cons, Option.some.injEq] at hj
          exact ⟨tail, by rw [hj]⟩
      apply ih hscan.of_cons (h := push h j v) (T := Function.update T j tail)
        (states := step E a b v states)
      · intro i
        by_cases hi : i = j
        · subst i; simp [push, hdecomp j, hT, List.reverse_cons]
        · simp [push, Function.update_of_ne hi, hdecomp i]
      · intro i
        by_cases hi : i = j
        · subst i
          simp only [Function.update_self]
          exact List.cons_sublist_cons.mp (hT ▸ hsub j)
        · rw [Function.update_of_ne hi]
          apply sublist_drop (hsub i)
          intro hi'
          exact hP.2 j i (Ne.symm hi) v
            (by simp [hdecomp j, hT])
            (by rw [hdecomp i]; exact List.mem_append_right _ (List.mem_of_head? hi'))
      · exact step_rep E a b hh ((mem_moves E a b).mpr (.inr
          ⟨j, use_of_next E a b hP hdecomp hT, rfl⟩))
    · apply ih hscan.of_cons (h := h) (T := T) (states := step E a b v states)
      · exact hdecomp
      · exact fun j => sublist_drop (hsub j) (fun hj => hv ⟨j, hj⟩)
      · exact step_rep E a b hh ((mem_moves E a b).mpr (.inl rfl))

theorem solve_complete {scan : List V} {P : History p V}
    (hP : Complete E a b P) (hscan : scan.Nodup) (hsub : ∀ j, P j <+ scan) :
    (solve E a b scan).isSome = true := by
  obtain ⟨t, ht, hf⟩ := sweep_reaches E a b hP hscan
    (h := fun _ => []) (T := P) (states := [fun _ => []])
    (by simp) hsub ⟨_, by simp, rfl⟩
  unfold solve
  cases he : List.find? (finished b) (sweepFrom E a b scan [fun _ => []]) with
  | none => exact False.elim (by simpa [hf] using (List.find?_eq_none.mp he) t ht)
  | some h => rfl

end Sweep

end DSPP.Logarithmic

