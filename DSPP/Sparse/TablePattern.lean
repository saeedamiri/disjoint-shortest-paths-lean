import DSPP.Sparse.TableCounter
import DSPP.Sparse.TableWitness

namespace DSPP.Sparse

open Instance Logarithmic

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {G : Instance V k}

/-- A word of crossings retains the parent demand and the ordered endpoint children of
each occurrence. Positions in the word distinguish repeated crossings. -/
abbrev CrossingTag (V : Type*) (k : ℕ) := Demand V k × Finset V × Finset V
abbrev CrossingPattern (V : Type*) (k : ℕ) := List (CrossingTag V k)

namespace CrossingPattern

def alphabet (ds : List (Demand V k)) (children : List (Finset V)) : List (CrossingTag V k) :=
  ds.flatMap fun d => children.flatMap fun A => children.map fun B => (d, A, B)

omit [Fintype V] [DecidableEq V] in
theorem mem_alphabet (ds : List (Demand V k)) (children : List (Finset V))
    (e : CrossingTag V k) : e ∈ alphabet ds children ↔
      e.1 ∈ ds ∧ e.2.1 ∈ children ∧ e.2.2 ∈ children := by
  rcases e with ⟨⟨i, u, v⟩, A, B⟩
  simp [alphabet]

omit [Fintype V] [DecidableEq V] in
theorem length_alphabet (ds : List (Demand V k)) (children : List (Finset V)) :
    (alphabet ds children).length = ds.length * children.length ^ 2 := by
  have h (cs : List (Finset V)) (d : Demand V k) :
      (cs.flatMap fun A => children.map fun B => (d, A, B)).length = cs.length * children.length := by
    induction cs with
    | nil => simp
    | cons A cs ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  induction ds with
  | nil => simp [alphabet]
  | cons d ds ih =>
    simp only [alphabet, List.flatMap_cons, List.length_append, List.length_cons, h]
    rw [← alphabet, ih, Nat.succ_mul, pow_two, Nat.add_comm]

def enumerate (ds : List (Demand V k)) (children : List (Finset V)) (limit : ℕ) :
    List (CrossingPattern V k) := boundedTuples (alphabet ds children) limit

omit [Fintype V] [DecidableEq V] in
theorem mem_enumerate {ds : List (Demand V k)} {children : List (Finset V)}
    {limit : ℕ} {p : CrossingPattern V k} : p ∈ enumerate ds children limit ↔
      p.length ≤ limit ∧ ∀ e ∈ p, e.1 ∈ ds ∧ e.2.1 ∈ children ∧ e.2.2 ∈ children := by
  simp [enumerate, mem_boundedTuples, mem_alphabet]

omit [Fintype V] [DecidableEq V] in
theorem length_enumerate (ds : List (Demand V k)) (children : List (Finset V)) (limit : ℕ) :
    (enumerate ds children limit).length ≤ (ds.length * children.length ^ 2 + 1) ^ limit := by
  simpa [enumerate, length_alphabet] using length_boundedTuples (alphabet ds children) limit

inductive End (V : Type*) (size : ℕ) where
  | fixed : V → End V size
  | tail : Fin size → End V size
  | head : Fin size → End V size

def owner (children : List (Finset V)) (v : V) : Option (Finset V) :=
  children.find? fun A => decide (v ∈ A)

def endChild (children : List (Finset V)) (p : CrossingPattern V k) :
    End V p.length → Option (Finset V)
  | .fixed v => owner children v
  | .tail j => some p[j].2.1
  | .head j => some p[j].2.2

def positions (p : CrossingPattern V k) (d : Demand V k) : List (Fin p.length) :=
  (List.finRange p.length).filter fun j => decide (p[j].1 = d)

def templates (p : CrossingPattern V k) (ds : List (Demand V k)) :
    List (Demand (End V p.length) k) :=
  ds.flatMap fun d =>
    chainL d.1 (.fixed d.2.1) ((positions p d).map fun j => (.tail j, .head j)) (.fixed d.2.2)

def childTemplates (children : List (Finset V)) (p : CrossingPattern V k)
    (ds : List (Demand V k)) (A : Finset V) : List (Demand (End V p.length) k) :=
  (templates p ds).filter fun t => decide (endChild children p t.2.1 = some A)

def ports (p : CrossingPattern V k) (A : Finset V) : List (Fin p.length) :=
  (List.finRange p.length).filter fun j => decide (p[j].2.1 = A ∨ p[j].2.2 = A)

omit [Fintype V] in
theorem mem_ports (p : CrossingPattern V k) (A : Finset V) (j : Fin p.length) :
    j ∈ ports p A ↔ p[j].2.1 = A ∨ p[j].2.2 = A := by simp [ports]

def check (p : CrossingPattern V k) (ds : List (Demand V k))
    (children : List (Finset V)) (width : ℕ) : Bool :=
  p.all (fun e => decide (e.2.1 ≠ e.2.2)) &&
    (templates p ds).all (fun t =>
      match endChild children p t.2.1 with
      | none => false
      | some A => decide (A ∈ children ∧ endChild children p t.2.2 = some A)) &&
    children.all (fun A => decide
      ((childTemplates children p ds A).length ≤ width))

omit [Fintype V] in
theorem check_spec (p : CrossingPattern V k) (ds : List (Demand V k))
    (children : List (Finset V)) (width : ℕ) : p.check ds children width = true ↔
    (∀ e ∈ p, e.2.1 ≠ e.2.2) ∧
    (∀ t ∈ p.templates ds, ∃ A ∈ children,
      endChild children p t.2.1 = some A ∧ endChild children p t.2.2 = some A) ∧
    ∀ A ∈ children, (childTemplates children p ds A).length ≤ width := by
  have h (t : Demand (End V p.length) k) :
      (match endChild children p t.2.1 with
      | none => false
      | some A => decide (A ∈ children ∧ endChild children p t.2.2 = some A)) = true ↔
      ∃ A ∈ children, endChild children p t.2.1 = some A ∧ endChild children p t.2.2 = some A := by
    cases endChild children p t.2.1 <;> simp [and_comm]
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, h, and_assoc]

private theorem chainL_first {X : Type*} (i : Fin k) (s t : X) (es : List (X × X)) :
    (chainL i s es t).map (fun d => d.2.1) = s :: es.map Prod.snd := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => simp [chainL, ih]

private theorem chainL_last {X : Type*} (i : Fin k) (s t : X) (es : List (X × X)) :
    (chainL i s es t).map (fun d => d.2.2) = es.map Prod.fst ++ [t] := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => simp [chainL, ih]

omit [Fintype V] in
theorem templates_use_ports (p : CrossingPattern V k) (ds : List (Demand V k))
    (j : Fin p.length) (hd : p[j].1 ∈ ds) :
    (∃ t ∈ p.templates ds, t.2.2 = .tail j) ∧ (∃ t ∈ p.templates ds, t.2.1 = .head j) := by
  let d := p[j].1
  let es : List (End V p.length × End V p.length) :=
    (positions p d).map (fun j => (.tail j, .head j))
  have hj : j ∈ positions p d := by simp [positions, d]
  have hj' : (End.tail j, End.head j) ∈ es := List.mem_map.mpr ⟨j, hj, rfl⟩
  let ts := chainL d.1 (.fixed d.2.1) es (.fixed d.2.2)
  have hts : ∀ t ∈ ts, t ∈ p.templates ds := fun t ht => List.mem_flatMap.mpr ⟨d, hd, ht⟩
  constructor
  · have h : End.tail j ∈ ts.map (fun d => d.2.2) := by
      rw [chainL_last]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hj', rfl⟩)
    obtain ⟨t, ht, he⟩ := List.mem_map.mp h
    exact ⟨t, hts t ht, he⟩
  · have h : End.head j ∈ ts.map (fun d => d.2.1) := by
      rw [chainL_first]
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, hj', rfl⟩)
    obtain ⟨t, ht, he⟩ := List.mem_map.mp h
    exact ⟨t, hts t ht, he⟩

private def End.ids {m : ℕ} : End V m → List (Fin m)
  | .fixed _ => []
  | .tail j => [j]
  | .head j => [j]

omit [Fintype V] in
theorem ports_le (p : CrossingPattern V k) (ds : List (Demand V k))
    (children : List (Finset V)) (width : ℕ) {A : Finset V} (hA : A ∈ children)
    (htags : ∀ j : Fin p.length, p[j].1 ∈ ds) (hp : p.check ds children width = true) :
    (ports p A).length ≤ 2 * width := by
  obtain ⟨_, hFit, hWidth⟩ := (check_spec p ds children width).mp hp
  let ts := childTemplates children p ds A
  let ids := ts.flatMap fun t => t.2.1.ids ++ t.2.2.ids
  have hSub : (ports p A).toFinset ⊆ ids.toFinset := by
    intro j hj
    rw [List.mem_toFinset, mem_ports] at hj
    obtain ⟨htail, hhead⟩ := templates_use_ports p ds j (htags j)
    rw [List.mem_toFinset]
    rcases hj with hj | hj
    · obtain ⟨t, ht, he⟩ := htail
      obtain ⟨B, _, hB, hB'⟩ := hFit t ht
      have hBA : B = A := by
        rw [he] at hB'
        exact (Option.some.inj hB').symm.trans hj
      subst B
      exact List.mem_flatMap.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true hB⟩,
        by simp [he, End.ids]⟩
    · obtain ⟨t, ht, he⟩ := hhead
      have h : endChild children p t.2.1 = some A := by
        rw [he]
        exact congrArg some hj
      exact List.mem_flatMap.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true h⟩, by simp [he, End.ids]⟩
  have hn : (ports p A).Nodup := (List.nodup_finRange _).filter _
  have hLen : ids.length ≤ 2 * ts.length := by
    have hEnd (e : End V p.length) : e.ids.length ≤ 1 := by cases e <;> simp [End.ids]
    have hList (xs : List (Demand (End V p.length) k)) :
        (xs.flatMap fun t => t.2.1.ids ++ t.2.2.ids).length ≤ 2 * xs.length := by
      induction xs with
      | nil => simp
      | cons t xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have h1 := hEnd t.2.1
        have h2 := hEnd t.2.2
        omega
    exact hList ts
  rw [← List.toFinset_card_of_nodup hn]
  exact (Finset.card_le_card hSub).trans ((List.toFinset_card_le (l := ids)).trans
    (hLen.trans (Nat.mul_le_mul_left 2 (hWidth A hA))))

theorem sum_filter_length_swap {α β : Type*} (l : List α) (r : List β)
    (p : α → β → Bool) :
    (r.map (fun b => (l.filter fun a => p a b).length)).sum =
      (l.map (fun a => (r.filter (p a)).length)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h (xs : List β) : (xs.map (fun b => if p a b then 1 else 0)).sum =
        (xs.filter (p a)).length := by
      induction xs with
      | nil => simp
      | cons b xs ih' => cases h : p a b <;> simp [h, ih', Nat.add_comm]
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    have he (b : β) : (if p a b then a :: l.filter (fun a => p a b)
        else l.filter (fun a => p a b)).length =
        (if p a b then 1 else 0) + (l.filter (fun a => p a b)).length := by
      cases p a b <;> simp [Nat.add_comm]
    simp_rw [he]
    rw [List.sum_map_add, h, ih]

omit [Fintype V] in
theorem total_ports_le (p : CrossingPattern V k) (children : List (Finset V))
    (hn : children.Nodup) :
    (children.map (fun A => (ports p A).length)).sum ≤ 2 * p.length := by
  unfold ports
  rw [sum_filter_length_swap]
  have hOne (j : Fin p.length) :
      (children.filter fun A => decide (p[j].2.1 = A ∨ p[j].2.2 = A)).length ≤ 2 := by
    have hn' := hn.filter (fun A => decide (p[j].2.1 = A ∨ p[j].2.2 = A))
    rw [← List.toFinset_card_of_nodup hn']
    refine (Finset.card_le_card (t := {p[j].2.1, p[j].2.2}) ?_).trans (Finset.card_insert_le _ _ |>.trans ?_)
    · intro A hA
      have hm := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hA)).2
      exact Finset.mem_insert.mpr (hm.elim (fun h => .inl h.symm)
        (fun h => .inr (Finset.mem_singleton.mpr h.symm)))
    · simp
  suffices h : ∀ js : List (Fin p.length),
      (js.map (fun j => (children.filter fun A => decide (p[j].2.1 = A ∨ p[j].2.2 = A)).length)).sum
        ≤ 2 * js.length by simpa using h (List.finRange p.length)
  intro js
  induction js with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h := hOne j
    omega

end CrossingPattern

end DSPP.Sparse
