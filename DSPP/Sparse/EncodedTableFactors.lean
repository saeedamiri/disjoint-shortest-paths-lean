import DSPP.Sparse.EncodedTableRows
import DSPP.Sparse.TableAssignment
import DSPP.Sparse.TableFactors

namespace DSPP.Sparse.EncodedFactors

variable {n k c x a : ℕ}

def endpointQuery (E : EncodedFactors n k c x a) : EndpointQuery c x a where
  ports i := (E.children.get i).ports
  localAccept := E.childAccept

@[simp] theorem endpointQuery_fix (E : EncodedFactors n k c x a) (j : Fin x) (v : Fin a) :
    (E.fix j v).endpointQuery = E.endpointQuery.fix j v := by
  unfold endpointQuery EndpointQuery.fix
  congr 1
  funext i loc
  exact E.childAccept_fix j v i loc

end DSPP.Sparse.EncodedFactors

namespace DSPP.Sparse.EncodedTable

open Instance Logarithmic CrossingPattern

variable {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ} {G : Instance V k}

def templateEnd (index : V ≃ Fin n) {crossings : ℕ} : End V crossings → EncodedEnd n crossings
  | .fixed v => .fixed (index v)
  | .tail j => .tail j
  | .head j => .head j

def template (index : V ≃ Fin n) {crossings : ℕ} (d : Demand (End V crossings) k) :
    Fin k × EncodedEnd n crossings × EncodedEnd n crossings :=
  (d.1, templateEnd index d.2.1, templateEnd index d.2.2)

def arcs (input : TableInput G) (index : V ≃ Fin n) :
    Vector (Fin n × Fin n) (arcAlphabet input).length :=
  Vector.ofFn fun a => ((index (arc input a).1), (index (arc input a).2))

def encode (input : TableInput G) (index : V ≃ Fin n) (rows : EncodedRowTrie)
    (p : CrossingPattern V k) (ds : List (Demand V k)) (cs : List (Finset V)) :
    EncodedFactors n k cs.length p.length (arcAlphabet input).length where
  arcs := arcs input index
  allowed := Vector.ofFn fun j => Vector.ofFn (legalArc input p j)
  children := Vector.ofFn fun c =>
    let A := cs[c]
    ⟨mask index A, ports p A, (childTemplates cs p ds A).map (template index)⟩
  rows := rows

private theorem readEnd_map (input : TableInput G) (index : V ≃ Fin n) {x : ℕ}
    (loc : Fin x → Option (Id input)) (e : End V x) :
    EncodedFactors.readEnd (arcs input index) loc (templateEnd index e) =
      (readEnd input loc e).map index := by
  cases e <;> simp [EncodedFactors.readEnd, readEnd, templateEnd, arcs, Option.map_map, Function.comp_def]

private theorem materialize_map (input : TableInput G) (index : V ≃ Fin n) {x : ℕ}
    (loc : Fin x → Option (Id input)) (t : Demand (End V x) k) :
    EncodedFactors.materialize (arcs input index) loc (template index t) =
      (materialize input loc t).map (demand index) := by
  rcases t with ⟨i, u, v⟩
  cases hu : readEnd input loc u <;> cases hv : readEnd input loc v <;>
    simp [EncodedFactors.materialize, materialize, demand, template, readEnd_map, hu, hv]

private theorem templates_mapM (input : TableInput G) (index : V ≃ Fin n) {x : ℕ}
    (loc : Fin x → Option (Id input)) (ts : List (Demand (End V x) k)) :
    (ts.map (template index)).mapM (EncodedFactors.materialize (arcs input index) loc) =
      (ts.mapM (materialize input loc)).map (List.map (demand index)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases ht : materialize input loc t <;> cases hs : ts.mapM (materialize input loc) <;>
      simp [List.mapM_cons, materialize_map, ih, ht, hs]

omit [Fintype V] in
private theorem ends_map (index : V ≃ Fin n) (d : Demand V k) :
    EncodedFactors.ends (demand index d) = (endpointList d).map index := by
  by_cases h : d.2.1 = d.2.2 <;> simp [EncodedFactors.ends, demand, endpointList, h]

omit [Fintype V] in
private theorem endpointCheck_encode (index : V ≃ Fin n) (A : Finset V) (ds : List (Demand V k)) :
    EncodedFactors.endpointCheck (mask index A) (ds.map (demand index)) = validEndpoints A ds := by
  have hends : (ds.map (demand index)).flatMap EncodedFactors.ends = (ds.flatMap endpointList).map index := by
    simp [List.flatMap_map, List.map_flatMap, Function.comp_def, ends_map]
  apply Bool.eq_iff_iff.mpr
  simp [EncodedFactors.endpointCheck, hends, List.nodup_map_iff index.injective, List.all_eq_true,
    validEndpoints_spec, demand]

theorem encode_endpointQuery (input : TableInput G) (index : V ≃ Fin n) (trie : EncodedRowTrie)
    (rows : EndpointRows V k) (hRows : Represents index trie rows)
    (p : CrossingPattern V k) (ds : List (Demand V k)) (cs : List (Finset V)) :
    (encode input index trie p ds cs).endpointQuery = p.query input rows ds cs := by
  have hp (c : Fin cs.length) : ((encode input index trie p ds cs).children.get c).ports = ports p cs[c] := by
    simp [encode]
  have hChild (c : Fin cs.length) (loc : Fin p.length → Option (Id input)) :
      (encode input index trie p ds cs).childAccept c loc = childAccept input rows p ds cs cs[c] loc := by
    simp only [EncodedFactors.childAccept, EncodedFactors.portCheck, EncodedFactors.conditionCheck,
      CrossingPattern.childAccept, encode, Vector.get_ofFn, List.all_nil, Bool.and_true]
    rw [templates_mapM]
    cases h : (childTemplates cs p ds cs[c]).mapM (materialize input loc) with
    | none => rfl
    | some D =>
      change (_ && (EncodedFactors.endpointCheck _ _ && (trie.lookup (key index cs[c] D)).1)) = _
      rw [endpointCheck_encode, hRows] <;> rfl
  unfold EncodedFactors.endpointQuery CrossingPattern.query
  congr 1
  · exact funext hp
  · exact funext fun c => funext (hChild c)

end DSPP.Sparse.EncodedTable
