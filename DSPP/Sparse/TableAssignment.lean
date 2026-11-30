import DSPP.Sparse.TableCounter

namespace DSPP.Sparse.EndpointQuery

variable {children crossings alphabet : ℕ}

/-- Conditioning changes only the Boolean weights at the endpoints of the variable.
It preserves ports, domains, and incidence bounds. -/
def fix (Q : EndpointQuery children crossings alphabet) (j : Fin crossings) (a : Fin alphabet) :
    EndpointQuery children crossings alphabet where
  ports := Q.ports
  localAccept c loc := Q.localAccept c loc &&
    (if j ∈ Q.ports c then decide (loc j = some a) else true)

theorem fix_spec (Q : EndpointQuery children crossings alphabet) (j : Fin crossings)
    (a : Fin alphabet) (hPort : ∃ c, j ∈ Q.ports c) (z : Assignment crossings alphabet) :
    (Q.fix j a).accepts z = true ↔ Q.accepts z = true ∧ z j = a := by
  simp only [accepts_spec]
  have hl (c : Fin children) : (Q.fix j a).localSetting c z = Q.localSetting c z := rfl
  constructor
  · intro h
    refine ⟨fun c => ?_, ?_⟩
    · have h' := h c
      rw [hl c] at h'
      exact (by simpa only [fix, Bool.and_eq_true] using h' :
        Q.localAccept c (Q.localSetting c z) = true ∧ _).1
    · obtain ⟨c, hc⟩ := hPort
      have h' := h c
      rw [hl c] at h'
      simp [fix, localSetting, hc] at h'
      exact h'.2
  · rintro ⟨h, rfl⟩ c
    rw [hl c]
    by_cases hc : j ∈ Q.ports c <;> simp [fix, h c, localSetting, hc]

/-- Recover identifiers using only conditioned count queries. At a variable, at most
`alphabet` queries are issued before continuing with a single selected value. -/
def selectValues (counter : EndpointCounter) (Q : EndpointQuery children crossings alphabet) :
    List (Fin crossings) → Option (List (Fin alphabet))
  | [] => if 0 < counter Q then some [] else none
  | j :: js => do
    let a ← (List.finRange alphabet).find? fun a => decide (0 < counter (Q.fix j a))
    let zs ← selectValues counter (Q.fix j a) js
    return a :: zs

theorem selectValues_sound (counter : EndpointCounter) (hc : counter.Exact)
    {Q : EndpointQuery children crossings alphabet}
    (hPorts : ∀ j : Fin crossings, ∃ c : Fin children, j ∈ Q.ports c)
    {js : List (Fin crossings)} {ys : List (Fin alphabet)} (hy : selectValues counter Q js = some ys) :
    ∃ z, Q.accepts z = true ∧ ys = js.map z := by
  induction js generalizing Q ys with
  | nil =>
    unfold selectValues at hy
    split at hy
    · rename_i h
      obtain ⟨z, hz⟩ := (EndpointCounter.pos_iff counter hc Q).mp h
      exact ⟨z, hz, (Option.some.inj hy).symm⟩
    · contradiction
  | cons j js ih =>
    change ((List.finRange alphabet).find? (fun a => decide (0 < counter (Q.fix j a)))).bind
      (fun a => (selectValues counter (Q.fix j a) js).bind (fun rest => some (a :: rest))) = some ys at hy
    obtain ⟨a, _, hValue⟩ := Option.bind_eq_some_iff.mp hy
    obtain ⟨rest, hRest, he⟩ := Option.bind_eq_some_iff.mp hValue
    obtain ⟨z, hz, rfl⟩ := ih (Q := Q.fix j a) hPorts hRest
    obtain ⟨hQ, rfl⟩ := (fix_spec Q j a (hPorts j) z).mp hz
    exact ⟨z, hQ, (Option.some.inj he).symm⟩

theorem selectValues_complete (counter : EndpointCounter) (hc : counter.Exact)
    {Q : EndpointQuery children crossings alphabet}
    (hPorts : ∀ j : Fin crossings, ∃ c : Fin children, j ∈ Q.ports c)
    (js : List (Fin crossings)) (h : ∃ z, Q.accepts z = true) :
    (selectValues counter Q js).isSome = true := by
  induction js generalizing Q with
  | nil => simp [selectValues, (EndpointCounter.pos_iff counter hc Q).mpr h]
  | cons j js ih =>
    obtain ⟨z, hz⟩ := h
    have hPos := (EndpointCounter.pos_iff counter hc (Q.fix j (z j))).mpr
      ⟨z, (fix_spec Q j (z j) (hPorts j) z).mpr ⟨hz, rfl⟩⟩
    let pred := fun a => decide (0 < counter (Q.fix j a))
    cases ha : (List.finRange alphabet).find? pred with
    | none => exact ((List.find?_eq_none.mp ha) (z j) (List.mem_finRange _) (decide_eq_true hPos)).elim
    | some a =>
      have ha' : pred a = true := List.find?_some (p := pred) ha
      have hSub := (EndpointCounter.pos_iff counter hc (Q.fix j a)).mp (of_decide_eq_true ha')
      have h := ih (Q := Q.fix j a) hPorts hSub
      unfold selectValues
      change ((List.finRange alphabet).find? pred >>= fun a =>
        selectValues counter (Q.fix j a) js >>= fun ys => some (a :: ys)).isSome = true
      rw [ha]
      obtain ⟨zs, hb⟩ := Option.isSome_iff_exists.mp h
      change ((selectValues counter (Q.fix j a) js).bind fun ys => some (a :: ys)).isSome = true
      rw [hb]
      rfl

def recoverAssignment (counter : EndpointCounter) (Q : EndpointQuery children crossings alphabet) :
    Option (Assignment crossings alphabet) := do
  let ys ← selectValues counter Q (List.finRange crossings)
  if h : ys.length = crossings then
    return fun j => ys[(Fin.cast h.symm j).val]
  else none

theorem recoverAssignment_sound (counter : EndpointCounter) (hc : counter.Exact)
    {Q : EndpointQuery children crossings alphabet}
    (hPorts : ∀ j : Fin crossings, ∃ c : Fin children, j ∈ Q.ports c)
    {z : Assignment crossings alphabet} (h : recoverAssignment counter Q = some z) :
    Q.accepts z = true := by
  unfold recoverAssignment at h
  obtain ⟨ys, hys, hy⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨x, hx, rfl⟩ := selectValues_sound counter hc hPorts hys
  split at hy
  · have he : x = z := by
      rw [← Option.some.inj hy]
      funext j
      simp [List.getElem_map, List.getElem_finRange]
    exact he ▸ hx
  · contradiction

theorem recoverAssignment_complete (counter : EndpointCounter) (hc : counter.Exact)
    {Q : EndpointQuery children crossings alphabet}
    (hPorts : ∀ j : Fin crossings, ∃ c : Fin children, j ∈ Q.ports c)
    (h : 0 < counter Q) : (recoverAssignment counter Q).isSome = true := by
  obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.mp
    (selectValues_complete counter hc hPorts (List.finRange crossings)
      ((EndpointCounter.pos_iff counter hc Q).mp h))
  obtain ⟨z, _, hlen⟩ := selectValues_sound counter hc hPorts hys
  have hn : ys.length = crossings := by simp [hlen]
  simp [recoverAssignment, hys, hn]

end DSPP.Sparse.EndpointQuery
