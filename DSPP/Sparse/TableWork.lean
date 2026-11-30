import DSPP.Sparse.TableEvaluator
import DSPP.Logarithmic.TableWork

namespace DSPP.Sparse

open Logarithmic CrossingPattern

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {G : Instance V k}

omit [Fintype V] [DecidableEq V] in
theorem pattern_slots (ds : List (Demand V k)) (children : List (Finset V))
    (width arity limit : ℕ) (hD : ds.length ≤ width) (hC : children.length ≤ arity) :
    (CrossingPattern.enumerate ds children limit).length ≤ (width * arity ^ 2 + 1) ^ limit := by
  refine (length_enumerate ds children limit).trans ?_
  gcongr

theorem binary_assignment_slots (input : TableInput G) (crossings width : ℕ)
    (h : crossings ≤ 2 * width) :
    Fintype.card (EndpointQuery.Assignment crossings (arcAlphabet input).length) ≤
      (Fintype.card V ^ 2 + 1) ^ (2 * width) := by
  change Fintype.card (Fin crossings → Fin (arcAlphabet input).length) ≤ _
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, length_arcAlphabet]
  refine (Nat.pow_le_pow_left (Nat.le_succ _) _).trans ?_
  exact Nat.pow_le_pow_right (Nat.zero_lt_succ _) h

theorem listedChildren_length (input : TableInput G) {U : Finset V} {children : Finset (Finset V)}
    (hp : Partition U children) : (listedChildren input children).length = children.card := by
  rw [← List.toFinset_card_of_nodup (listedChildren_nodup input children), listedChildren_keys input hp]

omit [Fintype V] in
theorem template_slots (p : CrossingPattern V k) (ds : List (Demand V k)) :
    (p.templates ds).length ≤ ds.length * (p.length + 1) := by
  have hl (i : Fin k) (s t : End V p.length) (es : List (End V p.length × End V p.length)) :
      (chainL i s es t).length = es.length + 1 := by
    induction es generalizing s with
    | nil => rfl
    | cons e es ih => simp [chainL, ih]
  induction ds with
  | nil => simp [templates]
  | cons d ds ih =>
    have hpos : (positions p d).length ≤ p.length := by
      simpa only [positions, List.length_finRange] using
        List.length_filter_le (fun j : Fin p.length => decide (p[j].1 = d)) (List.finRange p.length)
    simp only [templates, List.flatMap_cons, List.length_append, hl, List.length_map,
      List.length_cons, Nat.succ_mul]
    unfold templates at ih
    omega

def arcIdentifierBits (input : TableInput G) : ℕ := Nat.clog 2 ((arcAlphabet input).length + 1)

theorem arcIdentifier_fits (input : TableInput G) (a : Id input) :
    a.val < 2 ^ arcIdentifierBits input := by
  exact a.isLt.trans_le ((Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _))

theorem query_total_ports (input : TableInput G) (rows : EndpointRows V k) (p : CrossingPattern V k)
    (ds : List (Demand V k)) {cs : List (Finset V)} (hn : cs.Nodup) :
    (p.query input rows ds cs).totalPorts ≤ 2 * p.length := by
  have hl : (List.finRange cs.length).map (fun a : Fin cs.length => cs[a]) = cs := by
    rw [← List.ofFn_eq_map]
    exact List.ofFn_getElem
  unfold EndpointQuery.totalPorts
  change ((List.finRange cs.length).map (fun a : Fin cs.length => (ports p cs[a]).length)).sum ≤ _
  have hmap : (List.finRange cs.length).map (fun a : Fin cs.length => (ports p cs[a]).length) =
      ((List.finRange cs.length).map (fun a : Fin cs.length => cs[a])).map (fun A => (ports p A).length) := by
    rw [List.map_map]
    rfl
  rw [hmap, hl]
  exact total_ports_le p cs hn

theorem query_port_bounds (input : TableInput G) (rows : EndpointRows V k) (p : CrossingPattern V k)
    (ds : List (Demand V k)) {cs : List (Finset V)} {width limit : ℕ} (hn : cs.Nodup)
    (hm : p ∈ CrossingPattern.enumerate ds cs limit) (hc : p.check ds cs width = true) :
    (∀ a, ((p.query input rows ds cs).ports a).length ≤ 2 * width) ∧
      (p.query input rows ds cs).totalPorts ≤ 2 * limit := by
  obtain ⟨hl, ht⟩ := mem_enumerate.mp hm
  refine ⟨fun a => ?_, (query_total_ports input rows p ds hn).trans (Nat.mul_le_mul_left 2 hl)⟩
  exact ports_le p ds cs width (List.getElem_mem a.isLt)
    (fun j => (ht _ (List.getElem_mem j.isLt)).1) hc

theorem query_port_nodup (input : TableInput G) (rows : EndpointRows V k) (p : CrossingPattern V k)
    (ds : List (Demand V k)) (cs : List (Finset V)) (a : Fin cs.length) :
    ((p.query input rows ds cs).ports a).Nodup :=
  (List.nodup_finRange _).filter _

/-- Each identifier is sent to both endpoint children, in the order of its crossing
position. No other child reads it. -/
theorem query_port_endpoints (input : TableInput G) (rows : EndpointRows V k)
    (p : CrossingPattern V k) (ds : List (Demand V k)) {cs : List (Finset V)} {width limit : ℕ}
    (hn : cs.Nodup) (hm : p ∈ CrossingPattern.enumerate ds cs limit) (hc : p.check ds cs width = true)
    (j : Fin p.length) : ∃ a b : Fin cs.length, a ≠ b ∧
    ∀ x : Fin cs.length, j ∈ (p.query input rows ds cs).ports x ↔ x = a ∨ x = b := by
  have he := (mem_enumerate.mp hm).2 _ (List.getElem_mem j.isLt)
  have hne := (check_spec p ds cs width).mp hc |>.1 _ (List.getElem_mem j.isLt)
  obtain ⟨a, ha⟩ := List.mem_iff_get.mp he.2.1
  obtain ⟨b, hb⟩ := List.mem_iff_get.mp he.2.2
  have hInj := hn.injective_get
  refine ⟨a, b, fun h => hne (ha.symm.trans (h ▸ hb)), fun x => ?_⟩
  change j ∈ ports p cs[x] ↔ x = a ∨ x = b
  rw [mem_ports]
  exact or_congr ⟨fun h => hInj (h.symm.trans ha.symm), fun h => h ▸ ha.symm⟩
    ⟨fun h => hInj (h.symm.trans hb.symm), fun h => h ▸ hb.symm⟩

/-- Linear lookup on a representation of the completed rows, charging each inspected
record once. Equality of two finite keys can be implemented by the two subset scans. -/
def scanEndpointRows (target : Finset V × Finset (Demand V k)) :
    List (Finset V × Finset (Demand V k)) → Bool × ℕ
  | [] => (false, 0)
  | row :: rest =>
    if row = target then (true, 1)
    else
      let out := scanEndpointRows target rest
      (out.1, out.2 + 1)

omit [Fintype V] in
theorem scanEndpointRows_spec (target : Finset V × Finset (Demand V k))
    (records : List (Finset V × Finset (Demand V k))) :
    (scanEndpointRows target records).1 = entryPresent records.toFinset target.1 target.2 ∧
      (scanEndpointRows target records).2 ≤ records.length := by
  rcases target with ⟨U, D⟩
  induction records with
  | nil => simp [scanEndpointRows, entryPresent]
  | cons row records ih =>
    by_cases h : row = (U, D)
    · subst row
      simp [scanEndpointRows, entryPresent]
    · have h' : (U, D) ≠ row := Ne.symm h
      simpa [scanEndpointRows, entryPresent, h, h', Nat.succ_le_succ_iff] using ih

theorem entry_slots (input : TableInput G) (width : ℕ) (U : Finset V) :
    (demandLists input width U).length ≤ (k * Fintype.card V ^ 2 + 1) ^ width := by
  exact demandLists_length input width U

/-- Unit charges for the child query's record operations. A scan of a key of length
`key` uses at most `key²` elementary comparisons. Arc lookup charges a scan of its
identifier alphabet and a scan of the permitted-arc records for the selected role. -/
def endpointQueryRecordWork (vertices parents crossings children templates ports arcRecords rows key : ℕ) : ℕ :=
  parents * (crossings + 1) ^ 2 +
    templates * (children + 1) * (vertices + crossings + 1) +
    (ports + 2 * templates) * (vertices ^ 2 + arcRecords + ports + 1) +
    (rows + 1) * (key + 1) ^ 2

theorem endpointQueryRecordWork_le {vertices parents crossings children templates ports arcRecords rows key E : ℕ}
    (hv : vertices ≤ E) (hd : parents ≤ E) (hx : crossings ≤ E) (hc : children ≤ E)
    (ht : templates ≤ E) (hp : ports ≤ E) (ha : arcRecords ≤ E) (hr : rows ≤ E) (hk : key ≤ E) :
    endpointQueryRecordWork vertices parents crossings children templates ports arcRecords rows key
      ≤ 7 * (E + 1) ^ 3 := by
  calc
    _ ≤ endpointQueryRecordWork E E E E E E E E E := by
      unfold endpointQueryRecordWork
      gcongr
    _ ≤ _ := by
      unfold endpointQueryRecordWork
      ring_nf
      omega

end DSPP.Sparse
