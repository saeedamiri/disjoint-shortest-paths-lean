import DSPP.Logarithmic.Variation

open Classical

namespace DSPP.Logarithmic

noncomputable section

variable {α : Type*}

theorem arcSum_congr {f g : α → α → ℝ} {R : List α}
    (h : ∀ u v, (u, v) ∈ arcs R → f u v = g u v) : arcSum f R = arcSum g R := by
  unfold arcSum
  congr 1
  exact List.map_congr_left (fun e he => h e.1 e.2 he)

theorem arcSum_mono {f g : α → α → ℝ} {R : List α}
    (h : ∀ u v, (u, v) ∈ arcs R → f u v ≤ g u v) : arcSum f R ≤ arcSum g R := by
  induction R with
  | nil => simp
  | cons u R ih =>
    cases R with
    | nil => simp
    | cons v R =>
      simp only [arcSum_cons_cons]
      exact add_le_add (h u v (List.mem_cons_self ..))
        (ih fun a b he => h a b (List.mem_cons_of_mem _ he))

theorem arcSum_finset_sum {ι : Type*} (s : Finset ι) (f : ι → α → α → ℝ) (R : List α) :
    arcSum (fun u v => ∑ i ∈ s, f i u v) R = ∑ i ∈ s, arcSum (f i) R := by
  induction R with
  | nil => simp
  | cons u R ih =>
    cases R with
    | nil => simp
    | cons v R => simp only [arcSum_cons_cons, ih, Finset.sum_add_distrib]

theorem mem_of_mem_arcs {R : List α} {u v : α} (h : (u, v) ∈ arcs R) : u ∈ R ∧ v ∈ R := by
  induction R with
  | nil => simp [arcs] at h
  | cons a R ih =>
    cases R with
    | nil => simp [arcs] at h
    | cons b R =>
      change (u, v) ∈ (a, b) :: arcs (b :: R) at h
      rcases List.mem_cons.mp h with he | he
      · cases he
        simp
      · exact ⟨List.mem_cons_of_mem _ (ih he).1, List.mem_cons_of_mem _ (ih he).2⟩

theorem chain_rel_of_mem_arcs {rel : α → α → Prop} {R : List α} (hs : R.IsChain rel)
    {u v : α} (h : (u, v) ∈ arcs R) : rel u v := by
  induction R with
  | nil => simp [arcs] at h
  | cons a R ih =>
    cases R with
    | nil => simp [arcs] at h
    | cons b R =>
      change (u, v) ∈ (a, b) :: arcs (b :: R) at h
      obtain ⟨hab, ht⟩ := List.isChain_cons_cons.mp hs
      rcases List.mem_cons.mp h with he | he
      · cases he
        exact hab
      · exact ih ht he

theorem le_lastD_of_mem {R : List ℝ} (hR : R.Pairwise (· < ·))
    {x d : ℝ} (hx : x ∈ R) : x ≤ R.getLastD d := by
  induction R generalizing x with
  | nil => simp at hx
  | cons a R ih =>
    cases R with
    | nil => simpa using (List.mem_singleton.mp hx).le
    | cons b R =>
      obtain ⟨ha, ht⟩ := List.pairwise_cons.mp hR
      have hlast : (a :: b :: R).getLastD d = (b :: R).getLastD d := by
        simp only [List.getLastD_cons]
      rw [hlast]
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (ha b (by simp)).le.trans (ih ht (by simp))
      · exact ih ht hx

theorem no_level_between_adjacent {R : List ℝ} (hs : R.Pairwise (· < ·))
    {u v x : ℝ} (h : (u, v) ∈ arcs R) (hx : x ∈ R) : ¬ (u < x ∧ x < v) := by
  induction R with
  | nil => simp [arcs] at h
  | cons a R ih =>
    cases R with
    | nil => simp [arcs] at h
    | cons b R =>
      change (u, v) ∈ (a, b) :: arcs (b :: R) at h
      obtain ⟨ha, hb⟩ := List.pairwise_cons.mp hs
      rcases List.mem_cons.mp h with he | he
      · cases he
        rcases List.mem_cons.mp hx with rfl | hx
        · simp
        · rcases List.mem_cons.mp hx with rfl | hx
          · simp
          · exact fun hh => (not_lt_of_gt ((List.pairwise_cons.mp hb).1 _ hx)) hh.2
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact fun hh => (not_lt_of_gt (ha _ (mem_of_mem_arcs he).1)) hh.1
        · exact ih hb he hx

/-- Consecutive distinct levels include both endpoints of the radius range and all excluded
levels. Each gap is represented by its midpoint. -/
structure RadiusGrid (a b : ℝ) (excluded : Finset ℝ) where
  first : ℝ
  rest : List ℝ
  sorted : (first :: rest).Pairwise (· < ·)
  levels : ∀ x, x ∈ first :: rest ↔ x ∈ insert a (insert b excluded)

noncomputable def RadiusGrid.ofFinset (a b : ℝ) (excluded : Finset ℝ) :
    RadiusGrid a b excluded := by
  let s := insert a (insert b excluded)
  have ha : a ∈ s.sort := by simp [s]
  cases h : s.sort with
  | nil => simp [h] at ha
  | cons first rest =>
    exact ⟨first, rest, h ▸ s.sortedLT_sort.pairwise,
      fun x => by rw [← h]; simp [s]⟩

def clip (a b x : ℝ) : ℝ := max a (min b x)

theorem clip_mono (a b : ℝ) : Monotone (clip a b) := fun _ _ h =>
  max_le_max le_rfl (min_le_min le_rfl h)

theorem clip_of_between {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) : clip a b x = x := by
  simp [clip, min_eq_right hb, max_eq_right ha]

theorem clip_of_le_left {a b x : ℝ} (h : x ≤ a) : clip a b x = a :=
  max_eq_left ((min_le_right _ _).trans h)

theorem clip_of_right_le {a b x : ℝ} (hab : a ≤ b) (h : b ≤ x) : clip a b x = b := by
  simp [clip, min_eq_left h, max_eq_right hab]

theorem clip_sub_le {a b u v : ℝ} (huv : u ≤ v) : clip a b v - clip a b u ≤ v - u := by
  apply sub_le_iff_le_add.mpr
  unfold clip
  apply max_le
  · linarith [le_max_left a (min b u)]
  · rcases le_total b u with h | h
    · rw [min_eq_left h]
      linarith [min_le_left b v, le_max_right a b]
    · rw [min_eq_right h]
      linarith [min_le_right b v, le_max_right a u]

def midpoint (u v : ℝ) : ℝ := (u + v) / 2

def indicator (P : Prop) : ℝ := if P then 1 else 0

namespace RadiusGrid

variable {a b : ℝ} {excluded : Finset ℝ} (grid : RadiusGrid a b excluded)

def weight (a b u v : ℝ) : ℝ := clip a b v - clip a b u

/-- Unnormalized, gap-length weighted sum on the radius range. -/
def weighted (f : ℝ → ℝ) : ℝ :=
  arcSum (fun u v => weight a b u v * f (midpoint u v)) (grid.first :: grid.rest)

theorem adjacent_lt {u v : ℝ} (h : (u, v) ∈ arcs (grid.first :: grid.rest)) : u < v := by
  exact chain_rel_of_mem_arcs grid.sorted.isChain h

theorem weight_nonneg {u v : ℝ} (h : (u, v) ∈ arcs (grid.first :: grid.rest)) :
    0 ≤ weight a b u v := sub_nonneg.mpr (clip_mono a b (grid.adjacent_lt h).le)

theorem mem_level {x : ℝ} (h : x ∈ excluded) : x ∈ grid.first :: grid.rest :=
  (grid.levels x).mpr (by simp [h])

theorem midpoint_generic {u v : ℝ} (h : (u, v) ∈ arcs (grid.first :: grid.rest)) :
    midpoint u v ∉ excluded := by
  intro he
  apply no_level_between_adjacent grid.sorted h (grid.mem_level he)
  have huv := grid.adjacent_lt h
  unfold midpoint
  constructor <;> linarith

theorem sides_of_midpoint {u v p q : ℝ} (h : (u, v) ∈ arcs (grid.first :: grid.rest))
    (hp : p ∈ grid.first :: grid.rest) (hq : q ∈ grid.first :: grid.rest)
    (hl : p < midpoint u v) (hr : midpoint u v < q) : p ≤ u ∧ v ≤ q := by
  have huv := grid.adjacent_lt h
  have hv : midpoint u v < v := by unfold midpoint; linarith
  have hu : u < midpoint u v := by unfold midpoint; linarith
  exact ⟨le_of_not_gt fun hpu => no_level_between_adjacent grid.sorted h hp ⟨hpu, hl.trans hv⟩,
    le_of_not_gt fun hqv => no_level_between_adjacent grid.sorted h hq ⟨hu.trans hr, hqv⟩⟩

theorem midpoint_range (hab : a < b) {u v : ℝ}
    (h : (u, v) ∈ arcs (grid.first :: grid.rest)) (hw : 0 < weight a b u v) :
    a < midpoint u v ∧ midpoint u v < b := by
  have ha : a ∈ grid.first :: grid.rest := (grid.levels a).2 (by simp)
  have hb : b ∈ grid.first :: grid.rest := (grid.levels b).2 (by simp)
  have huv := grid.adjacent_lt h
  have h1 : a < v := by
    by_contra! hv
    simp [weight, clip_of_le_left hv, clip_of_le_left (huv.le.trans hv)] at hw
  have h2 : u < b := by
    by_contra! hu
    simp [weight, clip_of_right_le hab.le hu, clip_of_right_le hab.le (hu.trans huv.le)] at hw
  have h3 : a ≤ u := le_of_not_gt fun h' => no_level_between_adjacent grid.sorted h ha ⟨h', h1⟩
  have h4 : v ≤ b := le_of_not_gt fun h' => no_level_between_adjacent grid.sorted h hb ⟨h2, h'⟩
  unfold midpoint
  constructor <;> linarith

theorem weighted_add (f g : ℝ → ℝ) :
    grid.weighted (fun r => f r + g r) = grid.weighted f + grid.weighted g := by
  simp only [weighted, mul_add, arcSum_add]

theorem weighted_mul (c : ℝ) (f : ℝ → ℝ) :
    grid.weighted (fun r => c * f r) = c * grid.weighted f := by
  simp only [weighted, mul_left_comm _ c, arcSum_mul]

theorem weighted_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) :
    grid.weighted (fun r => ∑ i ∈ s, f i r) = ∑ i ∈ s, grid.weighted (f i) := by
  simp only [weighted, Finset.mul_sum, arcSum_finset_sum]

theorem weighted_mono (f g : ℝ → ℝ) (hab : a < b)
    (hle : ∀ r, a < r → r < b → r ∉ excluded → f r ≤ g r) :
    grid.weighted f ≤ grid.weighted g := by
  apply arcSum_mono
  intro u v h
  have hn := grid.weight_nonneg h
  rcases hn.eq_or_lt with he | hp
  · simp only [← he, zero_mul, le_refl]
  · obtain ⟨hl, hr⟩ := grid.midpoint_range hab h hp
    exact mul_le_mul_of_nonneg_left (hle _ hl hr (grid.midpoint_generic h)) hn

theorem weighted_const (hab : a < b) (c : ℝ) : grid.weighted (fun _ => c) = (b - a) * c := by
  have ha : a ∈ grid.first :: grid.rest := (grid.levels a).2 (by simp)
  have hb : b ∈ grid.first :: grid.rest := (grid.levels b).2 (by simp)
  have hfirst : grid.first ≤ a := by
    rcases List.mem_cons.mp ha with he | ha
    · exact he.ge
    · exact ((List.pairwise_cons.mp grid.sorted).1 _ ha).le
  have hlast : b ≤ grid.rest.getLastD grid.first := by
    have h := le_lastD_of_mem (d := grid.first) grid.sorted hb
    simpa only [List.getLastD_cons] using h
  calc
    _ = arcSum (fun u v => c * weight a b u v) (grid.first :: grid.rest) :=
      arcSum_congr fun u v _ => mul_comm (weight a b u v) c
    _ = _ := by
      rw [arcSum_mul]
      change c * ((arcs (grid.first :: grid.rest)).map fun e => clip a b e.2 - clip a b e.1).sum = _
      rw [sum_arc_differences, clip_of_le_left hfirst, clip_of_right_le hab.le hlast]
      ring

/-- A threshold event between two excluded levels has weight at most their distance. -/
theorem weighted_interval {p q : ℝ} (hp : p ∈ excluded) (hq : q ∈ excluded) (hpq : p ≤ q) :
    grid.weighted (fun r => indicator (p < r ∧ r < q)) ≤ q - p := by
  have hstep {u v : ℝ} (h : (u, v) ∈ arcs (grid.first :: grid.rest)) :
      weight a b u v * indicator (p < midpoint u v ∧ midpoint u v < q) ≤
        clip p q v - clip p q u := by
    unfold indicator
    split_ifs with hm
    · obtain ⟨hl, hr⟩ := grid.sides_of_midpoint h (grid.mem_level hp) (grid.mem_level hq) hm.1 hm.2
      have huv := grid.adjacent_lt h
      rw [mul_one, clip_of_between (hl.trans huv.le) hr,
        clip_of_between hl (huv.le.trans hr)]
      exact clip_sub_le huv.le
    · simp only [mul_zero, sub_nonneg]
      exact clip_mono p q (grid.adjacent_lt h).le
  calc
    _ ≤ arcSum (fun u v => clip p q v - clip p q u) (grid.first :: grid.rest) :=
      arcSum_mono fun _ _ h => hstep h
    _ = clip p q (grid.rest.getLastD grid.first) - clip p q grid.first :=
      sum_arc_differences _ _ _
    _ ≤ q - p := by
      exact sub_le_sub (max_le hpq (min_le_left ..)) (le_max_left ..)

/-- Average over the finite weighted radius gaps and a nonempty finite set of priorities. -/
theorem exists_of_weighted_sum_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (hab : a < b) (N : ℕ) (count : ℝ → ι → ℕ)
    (h : grid.weighted (fun r => ∑ p ∈ s, (count r p : ℝ)) ≤ (b - a) * s.card * N) :
    ∃ r, a < r ∧ r < b ∧ r ∉ excluded ∧ ∃ p ∈ s, count r p ≤ N := by
  by_contra! hn
  have hlow : grid.weighted (fun _ => (s.card : ℝ) * ((N : ℝ) + 1)) ≤
      grid.weighted (fun r => ∑ p ∈ s, (count r p : ℝ)) := by
    apply grid.weighted_mono _ _ hab
    intro r hl hr he
    calc
      _ = ∑ _ ∈ s, ((N : ℝ) + 1) := by simp [nsmul_eq_mul, mul_add]
      _ ≤ _ := Finset.sum_le_sum fun p hp => by
        exact_mod_cast (Nat.succ_le_of_lt (hn r hl hr he p hp))
  rw [grid.weighted_const hab] at hlow
  have hpos : 0 < (b - a) * (s.card : ℝ) :=
    mul_pos (sub_pos.mpr hab) (by exact_mod_cast hs.card_pos)
  nlinarith [hlow.trans h]

end RadiusGrid

end

end DSPP.Logarithmic
