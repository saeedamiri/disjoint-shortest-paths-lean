import DSPP.Sparse.CountingProvider
import Mathlib.Data.List.Nodup

namespace DSPP.Sparse.CountingProvider

open Groundwork

private theorem ofWord_native (word : List Bool) : ofWord word = (BitVec.ofBoolListLE word).toNat := by
  induction word with
  | nil => rfl
  | cons b w ih => simp [ofWord, BitVec.ofBoolListLE, ih, Nat.add_comm, Nat.mul_comm]

private theorem block_native (alphabet : ℕ) (word : List Bool) :
    block alphabet word = (EncodedArcWord.read alphabet word).map Fin.val := by
  simp only [block, EncodedArcWord.read, ofWord_native]
  split <;> simp_all

private theorem chunks_native (width alphabet count : ℕ) (word : List Bool)
    (hLen : word.length = count * width) :
    (chunks (List.replicate count width) word).mapM (block alphabet) =
      (EncodedArcWord.unpack width alphabet count word).map (List.map Fin.val) := by
  induction count generalizing word with
  | zero =>
    have h : word = [] := List.length_eq_zero_iff.mp (by simpa using hLen)
    subst word
    rfl
  | succ count ih =>
    have hFront : width ≤ word.length := by rw [hLen, Nat.succ_mul]; omega
    have hRest : (word.drop width).length = count * width := by
      rw [List.length_drop, hLen, Nat.succ_mul]
      omega
    simp only [List.replicate_succ, chunks, List.mapM_cons, block_native, EncodedArcWord.unpack, hFront,
      ↓reduceIte]
    rw [ih _ hRest]
    cases EncodedArcWord.read alphabet (word.take width) <;>
      cases EncodedArcWord.unpack width alphabet count (word.drop width) <;> rfl

private theorem node_native {x : ℕ} (width alphabet : ℕ) (scope : List (Fin x)) (word : List Bool) :
    node width alphabet (scope.map Fin.val) word = (if word.length = scope.length * width then
      some ((EncodedArcWord.unpack width alphabet scope.length word).map (List.map Fin.val)) else none) := by
  by_cases h : word.length = scope.length * width
  · simp [node, h, List.map_map, List.map_const', allMap_eq_mapM, chunks_native width alphabet _ _ h]
  · simp [node, h]

private theorem any_has {α : Type} [DecidableEq α] (l : List α) (a : α) :
    l.any (fun b => decide (b = a)) = decide (a ∈ l) := by
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true]

private theorem demandCode_injective {n k : ℕ} : Function.Injective (demandCode (n := n) (k := k)) := by
  rintro ⟨i, u, v⟩ ⟨j, a, b⟩ h
  simpa only [demandCode, Prod.mk.injEq, Fin.ext_iff] using h

private theorem valueAt_native {x a : ℕ} (scope : List (Fin x)) (values : List (Fin a)) (j : Fin x) :
    valueAt ((scope.map Fin.val).zip (values.map Fin.val)) j.val =
      (EncodedSlots.get scope values j).map Fin.val := by
  induction scope generalizing values with
  | nil => rfl
  | cons v scope ih =>
    cases values with
    | nil => rfl
    | cons w values =>
      by_cases h : v = j
      · simp [valueAt, EncodedSlots.get, h]
      · have hv : v.val ≠ j.val := fun h' => h (Fin.ext h')
        simpa [valueAt, EncodedSlots.get, h, hv] using ih values

private theorem localValue_native {x a : ℕ} (ports scope : List (Fin x)) (values : List (Fin a)) (j : Fin x) :
    localValue (ports.map Fin.val) ((scope.map Fin.val).zip (values.map Fin.val)) j.val =
      (if j ∈ ports then EncodedSlots.get scope values j else none).map Fin.val := by
  have h : j.val ∈ ports.map Fin.val ↔ j ∈ ports := by simp [Fin.ext_iff]
  by_cases hj : j ∈ ports <;> simp [localValue, any_has, h, hj, valueAt_native]

private theorem readEnd_native {n x a : ℕ} (arcs : Vector (Fin n × Fin n) a)
    (ports scope : List (Fin x)) (values : List (Fin a)) (e : EncodedEnd n x) :
    readEnd (List.ofFn fun i : Fin a => ((arcs.get i).1.val, (arcs.get i).2.val))
      (ports.map Fin.val) ((scope.map Fin.val).zip (values.map Fin.val)) (endCode e) =
      (EncodedFactors.readEnd arcs (fun j => if j ∈ ports then EncodedSlots.get scope values j else none) e).map Fin.val := by
  cases e with
  | fixed v => rfl
  | tail j =>
    simp only [endCode, readEnd, localValue_native, EncodedFactors.readEnd]
    split <;> rename_i h
    · cases EncodedSlots.get scope values j <;> simp [getD_ofFn]
    · rfl
  | head j =>
    simp only [endCode, readEnd, localValue_native, EncodedFactors.readEnd]
    split <;> rename_i h
    · cases EncodedSlots.get scope values j <;> simp [getD_ofFn]
    · rfl

private theorem materialize_native {n k x a : ℕ} (arcs : Vector (Fin n × Fin n) a)
    (ports scope : List (Fin x)) (values : List (Fin a))
    (t : Fin k × EncodedEnd n x × EncodedEnd n x) :
    materialize (List.ofFn fun i : Fin a => ((arcs.get i).1.val, (arcs.get i).2.val))
      (ports.map Fin.val) ((scope.map Fin.val).zip (values.map Fin.val))
      (t.1.val, endCode t.2.1, endCode t.2.2) =
      (EncodedFactors.materialize arcs (fun j => if j ∈ ports then EncodedSlots.get scope values j else none) t).map demandCode := by
  simp only [materialize, readEnd_native, EncodedFactors.materialize]
  cases EncodedFactors.readEnd arcs (fun j => if j ∈ ports then EncodedSlots.get scope values j else none) t.2.1 <;>
    cases EncodedFactors.readEnd arcs (fun j => if j ∈ ports then EncodedSlots.get scope values j else none) t.2.2 <;> rfl

private theorem mapM_natural {α β γ δ : Type} (src : List α) (encode : α → β) (result : γ → δ)
    (f : β → Option δ) (g : α → Option γ) (h : ∀ x, f (encode x) = (g x).map result) :
    (src.map encode).mapM f = (src.mapM g).map (List.map result) := by
  induction src with
  | nil => rfl
  | cons x src ih =>
    simp only [List.map_cons, List.mapM_cons, h, ih]
    cases g x <;> cases src.mapM g <;> rfl

private theorem ends_native {n k : ℕ} (d : EncodedDemand n k) :
    ends (demandCode d) = (EncodedFactors.ends d).map Fin.val := by
  by_cases h : d.2.1 = d.2.2
  · simp [ends, demandCode, EncodedFactors.ends, h]
  · simp [ends, demandCode, EncodedFactors.ends, h, ← Fin.val_ne_iff]

private theorem endpoints_native {n k : ℕ} (mask : Vector Bool n) (ds : List (EncodedDemand n k)) :
    endpointsOK mask.toList (ds.map demandCode) = EncodedFactors.endpointCheck mask ds := by
  have hUsed : (ds.map demandCode).flatMap ends = (ds.flatMap EncodedFactors.ends).map Fin.val := by
    simp [List.flatMap_map, List.map_flatMap, Function.comp_def, ends_native]
  have hDup (xs : List ℕ) : xs.all (fun v => decide (xs.count v = 1)) = decide xs.Nodup := by
    apply Bool.eq_iff_iff.mpr
    simp [List.all_eq_true, List.nodup_iff_count_eq_one]
  have hNodup : ((ds.flatMap EncodedFactors.ends).map Fin.val).Nodup ↔ (ds.flatMap EncodedFactors.ends).Nodup :=
    ⟨List.Nodup.of_map Fin.val, List.Nodup.map Fin.val_injective⟩
  simp [endpointsOK, EncodedFactors.endpointCheck, hUsed, hDup, hNodup, demandCode, getD_toList]

private theorem key_native {n k : ℕ} (mask : Vector Bool n) (ds : List (EncodedDemand n k)) :
    rowKey mask.toList ((EncodedFactors.demandAlphabet n k).map demandCode) (ds.map demandCode) =
      EncodedFactors.rowKey mask ds := by
  have hEq (u : EncodedDemand n k) : demandCode u ∈ ds.map demandCode ↔ u ∈ ds := by
    simp [List.mem_map, demandCode_injective.eq_iff]
  simp [rowKey, EncodedFactors.rowKey, List.map_map, Function.comp_def, any_has, hEq]

private theorem mem_ports {x : ℕ} (ports : List (Fin x)) (j : Fin x) :
    j.val ∈ ports.map Fin.val ↔ j ∈ ports := by simp [Fin.ext_iff]

private theorem ports_native {x a : ℕ} (allowed : Vector (Vector Bool a) x)
    (ports scope : List (Fin x)) (values : List (Fin a)) :
    portsOK (List.ofFn fun j : Fin x => (allowed.get j).toList) (ports.map Fin.val)
      ((scope.map Fin.val).zip (values.map Fin.val)) =
    ports.all (fun j => (if j ∈ ports then EncodedSlots.get scope values j else none).any
      (fun a => (allowed.get j).get a)) := by
  simp only [portsOK, List.all_map, Function.comp_def, localValue_native, getD_ofFn]
  congr 1
  funext j
  split <;> rename_i h
  · cases EncodedSlots.get scope values j <;> simp [getD_toList]
  · rfl

private theorem conditions_native {x a : ℕ} (conditions : List (Fin x × Fin a))
    (ports scope : List (Fin x)) (values : List (Fin a)) :
    conditionsOK (conditions.map fun p => (p.1.val, p.2.val)) (ports.map Fin.val)
      ((scope.map Fin.val).zip (values.map Fin.val)) =
    conditions.all (fun p => if p.1 ∈ ports then decide (EncodedSlots.get scope values p.1 = some p.2) else true) := by
  simp only [conditionsOK, List.all_map, Function.comp_def, any_has, mem_ports, decide_eq_true_eq, valueAt_native]
  congr 1
  funext p
  cases EncodedSlots.get scope values p.1 <;> simp [Fin.ext_iff]

private theorem child_native {n k c x a g : ℕ} (Q : PreparedQueries n k c x a g)
    (scope : List (Fin x)) (values : List (Fin a)) (i : Fin c) :
    childAccept (encode Q).2.1 (((scope.map Fin.val).zip (values.map Fin.val)))
      (childRecord (Q.factors.children.get i)) =
    Q.factors.childAccept i (fun j => if j ∈ (Q.factors.children.get i).ports then
      EncodedSlots.get scope values j else none) := by
  let t := Q.factors.children.get i
  let loc : Fin x → Option (Fin a) := fun j => if j ∈ t.ports then EncodedSlots.get scope values j else none
  have hMat := mapM_natural t.templates
    (fun p => (p.1.val, endCode p.2.1, endCode p.2.2)) demandCode _ _
      (materialize_native Q.factors.arcs t.ports scope values)
  dsimp only [childAccept, EncodedFactors.childAccept, encode, childRecord, EncodedFactors.portCheck,
    EncodedFactors.conditionCheck]
  rw [allMap_eq_mapM, hMat, ports_native, conditions_native]
  change _ = _ && (match t.templates.mapM (EncodedFactors.materialize Q.factors.arcs loc) with
    | none => false
    | some ds => EncodedFactors.endpointCheck t.mask ds &&
        (Q.factors.rows.lookup (EncodedFactors.rowKey t.mask ds)).1) && _
  cases h : t.templates.mapM (EncodedFactors.materialize Q.factors.arcs loc) with
  | none => simp [h, loc, t]
  | some ds =>
    simp only [h, Option.map_some, Option.getD_some, endpoints_native, key_native, any_has, mem_positiveKeys,
      decide_eq_true_eq]
    simp [loc, t]

private theorem group_native {n k c x a g : ℕ} (Q : PreparedQueries n k c x a g)
    (i : Fin g) (values : List (Fin a)) :
    groupAccept (encode Q).2.1 (groupRecord Q.plan i) (values.map Fin.val) =
      (Q.plan.members.get i).all (fun t => Q.factors.childAccept t (Q.plan.localSetting Q.factors i values t)) := by
  simp only [groupAccept, groupRecord, List.all_map, Function.comp_def]
  congr 1
  funext t
  have hRead : (encode Q).2.1.2.2.1.getD t.val ([], [], []) = childRecord (Q.factors.children.get t) :=
    getD_ofFn _ t _
  rw [hRead, child_native]
  rfl

private theorem encode_word {a : ℕ} (width : ℕ) (i : Fin a) :
    toWord width i.val = EncodedArcWord.encode width i := by
  suffices h : ∀ (width m : ℕ), toWord width m = List.ofFn (fun j : Fin width => m.testBit j.val) from h width i.val
  intro width m
  induction width generalizing m with
  | zero => rfl
  | succ width ih => simp [toWord, List.ofFn_succ, Nat.testBit_succ, Nat.testBit_zero, ih]

private theorem label_native {n k c x a g : ℕ} (Q : PreparedQueries n k c x a g)
    (i j : Fin g) (values : List (Fin a)) :
    label (encode Q).1 (groupRecord Q.plan i) j.val (values.map Fin.val) =
      Q.plan.extractLabel Q.width i j values := by
  simp only [label, encode, groupRecord, List.length_replicate, getD_ofFn, List.filterMap_map,
    Function.comp_def, valueAt_native, ← List.map_filterMap, List.flatMap_map,
    EncodedGroupPlan.extractLabel, EncodedArcWord.pack, encode_word]

private theorem nodeAnswer_native {n k c x a g : ℕ} (Q : PreparedQueries n k c x a g) (i : Fin g)
    (word : List Bool) :
    node (encode Q).1.length (encode Q).2.1.1.length (groupRecord Q.plan i).1 word =
      (Q.plan.nodeAnswer Q.width a i word).map (Option.map (List.map Fin.val)) := by
  simp only [encode, List.length_replicate, List.length_ofFn, groupRecord, node_native,
    EncodedGroupPlan.nodeAnswer, EncodedGroupPlan.decode]
  split <;> rfl

theorem answer_agrees {n k c x a g : ℕ} (Q : PreparedQueries n k c x a g) (b : ℕ) (w : CountingQuery.Wire) :
    answer (encode Q, w) = (Q.wire b w).1 := by
  have hGroups : (encode Q).2.2.length = g := List.length_ofFn
  have hGet (i : Fin g) : (encode Q).2.2.getD i.val ([], [], []) = groupRecord Q.plan i := getD_ofFn _ i _
  unfold PreparedQueries.wire EncodedGroupPlan.wireQueryAnswer
  rcases w with ⟨i, w⟩ | (⟨i, w⟩ | (⟨⟨i, j⟩, w, v⟩ | ⟨⟨i, j⟩, w, θ⟩))
  · by_cases hi : i < g
    · let i' : Fin g := ⟨i, hi⟩
      have h := hGet i'
      simp [answer, memberAnswer, hGroups, hi, h, CountingQuery.decode, EncodedGroupPlan.queryAnswer,
        nodeAnswer_native, integerBit]
    · simp [answer, memberAnswer, hGroups, hi, CountingQuery.decode]
  · by_cases hi : i < g
    · let i' : Fin g := ⟨i, hi⟩
      have h := hGet i'
      cases hb : (Q.plan.nodeAnswer Q.width a i' w).join <;>
        simp [answer, weightAnswer, hGroups, hi, h, CountingQuery.decode, EncodedGroupPlan.queryAnswer,
          nodeAnswer_native, Option.join_map_eq_map_join, hb, group_native, integerBit, i']
    · simp [answer, weightAnswer, hGroups, hi, CountingQuery.decode]
  · by_cases hij : i < g ∧ j < g
    · let i' : Fin g := ⟨i, hij.1⟩
      let j' : Fin g := ⟨j, hij.2⟩
      have hI := hGet i'
      have hJ := hGet j'
      by_cases h : i = j
      · simp [answer, interactionAnswer, hGroups, hij, h, CountingQuery.decode, EncodedGroupPlan.queryAnswer, Fin.ext_iff]
      · cases hw : (Q.plan.nodeAnswer Q.width a i' w).join <;>
          cases hv : (Q.plan.nodeAnswer Q.width a j' v).join <;>
          simp [answer, interactionAnswer, hGroups, hij.1, hij.2, hI, hJ, h, CountingQuery.decode,
            EncodedGroupPlan.queryAnswer, nodeAnswer_native, Option.join_map_eq_map_join, hw, hv,
            label_native, Fin.ext_iff, integerBit, i', j']
    · have hBad : ¬ (i < g ∧ j < g ∧ i ≠ j) := fun h => hij ⟨h.1, h.2.1⟩
      simp [answer, interactionAnswer, hGroups, hij, hBad, CountingQuery.decode]
  · by_cases hij : i < g ∧ j < g
    · let i' : Fin g := ⟨i, hij.1⟩
      let j' : Fin g := ⟨j, hij.2⟩
      have hI := hGet i'
      by_cases h : i = j
      · simp [answer, factorAnswer, hGroups, hij, h, CountingQuery.decode, EncodedGroupPlan.queryAnswer, Fin.ext_iff]
      · cases hb : (Q.plan.nodeAnswer Q.width a i' w).join <;>
          by_cases hθ : θ.length = ((Q.plan.shared.get i').get j').length * Q.width <;>
          simp [answer, factorAnswer, hGroups, hij.1, hij.2, hI, h, CountingQuery.decode,
            EncodedGroupPlan.queryAnswer, groupRecord, getD_ofFn, nodeAnswer_native, Option.join_map_eq_map_join,
            hθ, hb, label_native, Fin.ext_iff, integerBit, i', j']
    · have hBad : ¬ (i < g ∧ j < g ∧ i ≠ j) := fun h => hij ⟨h.1, h.2.1⟩
      simp [answer, factorAnswer, hGroups, hij, hBad, CountingQuery.decode]

end DSPP.Sparse.CountingProvider
