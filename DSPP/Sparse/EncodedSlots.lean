import DSPP.Sparse.EncodedArcWord

namespace DSPP.Sparse.EncodedSlots

variable {crossings alphabet : ℕ}

/-- Read the value at a crossing position in a list of group-local slots. -/
def get : List (Fin crossings) → List (Fin alphabet) → Fin crossings → Option (Fin alphabet)
  | i :: is, a :: as, j => if i = j then some a else get is as j
  | _, _, _ => none

theorem get_none {is : List (Fin crossings)} {as : List (Fin alphabet)} {j : Fin crossings}
    (h : j ∉ is) : get is as j = none := by
  induction is generalizing as with
  | nil => rfl
  | cons i is ih =>
    cases as with
    | nil => rfl
    | cons a as =>
      simp only [List.mem_cons, not_or] at h
      simp [get, Ne.symm h.1, ih h.2]

theorem get_map (is : List (Fin crossings)) (z : Fin crossings → Fin alphabet) (j : Fin crossings) :
    get is (is.map z) j = if j ∈ is then some (z j) else none := by
  induction is with
  | nil => simp [get]
  | cons i is ih =>
    by_cases h : i = j
    · subst i
      simp [get]
    · simp [get, h, Ne.symm h, ih]

theorem get_exists {is : List (Fin crossings)} {as : List (Fin alphabet)}
    (hlen : as.length = is.length) {j : Fin crossings} (hj : j ∈ is) :
    ∃ a, get is as j = some a := by
  induction is generalizing as with
  | nil => simp at hj
  | cons i is ih =>
    cases as with
    | nil => simp at hlen
    | cons a as =>
      by_cases h : i = j
      · exact ⟨a, by simp [get, h]⟩
      · have hm : j ∈ is := (List.mem_cons.mp hj).resolve_left (Ne.symm h)
        obtain ⟨b, hb⟩ := ih (by simpa using hlen) hm
        exact ⟨b, by simp [get, h, hb]⟩

theorem eq_map {is : List (Fin crossings)} {as : List (Fin alphabet)}
    (hn : is.Nodup) (hlen : as.length = is.length) (z : Fin crossings → Fin alphabet)
    (hget : ∀ j ∈ is, get is as j = some (z j)) : as = is.map z := by
  induction is generalizing as with
  | nil => simp_all
  | cons i is ih =>
    cases as with
    | nil => simp at hlen
    | cons a as =>
      have ha := hget i (by simp)
      simp only [get, ↓reduceIte, Option.some.injEq] at ha
      refine congrArg₂ List.cons ha (ih (List.nodup_cons.mp hn).2 (by simpa using hlen) ?_)
      intro j hj
      have hij : i ≠ j := fun he => (List.nodup_cons.mp hn).1 (he ▸ hj)
      simpa [get, hij] using hget j (List.mem_cons_of_mem _ hj)

theorem filterMap_eq_iff {α β : Type*} (is : List α) (f g : α → Option β)
    (hf : ∀ i ∈ is, ∃ a, f i = some a) (hg : ∀ i ∈ is, ∃ a, g i = some a) :
    is.filterMap f = is.filterMap g ↔ ∀ i ∈ is, f i = g i := by
  induction is with
  | nil => simp
  | cons i is ih =>
    obtain ⟨a, ha⟩ := hf i (by simp)
    obtain ⟨b, hb⟩ := hg i (by simp)
    have ht := ih (fun j hj => hf j (List.mem_cons_of_mem i hj))
      (fun j hj => hg j (List.mem_cons_of_mem i hj))
    simp [ha, hb, ht]

theorem length_filterMap {α β : Type*} (is : List α) (f : α → Option β)
    (h : ∀ i ∈ is, ∃ a, f i = some a) : (is.filterMap f).length = is.length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨a, ha⟩ := h i (by simp)
    simp [ha, ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

end DSPP.Sparse.EncodedSlots
