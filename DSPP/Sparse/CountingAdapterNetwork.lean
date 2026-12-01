import DSPP.Sparse.SolverBackend
import ExplicitCost.GroupingDefs

namespace DSPP.Sparse.CountingAdapter

open Groundwork Printed ExplicitCost

def pinnedNetwork {g : ℕ} (N : CountingNetwork g) : Eight.SecNetworks.Net g where
  len := N.length
  S := N.settings
  W := N.weight
  Ψ := N.interaction
  c := N.capacity
  f := N.factor

private theorem bitWords_eq_words (n : ℕ) : bitWords n = words n :=
  Finset.ext fun _ => mem_bitWords.trans mem_words.symm

@[simp] theorem pinnedNetwork_value {g : ℕ} (N : CountingNetwork g) :
    (pinnedNetwork N).value = N.value := rfl

@[simp] theorem pinnedNetwork_capacity {g : ℕ} (N : CountingNetwork g) :
    (pinnedNetwork N).U = N.totalCapacity := rfl

theorem pinnedNetwork_is {g P B : ℕ} (N : CountingNetwork g) (h : N.Valid P B) :
    (pinnedNetwork N).Is P B where
  P_pos := h.positiveLengthBudget
  B_pos := h.positiveBitBudget
  len_S _ _ hw := ((CountingNetwork.mem_settings N).mp hw).1
  len_le := h.lengthBound
  Ψ_symm := h.symmetricInteraction
  c_symm := h.symmetricCapacity
  fact a b hab x hx y hy := by
    simpa only [pinnedNetwork, bitWords_eq_words] using h.factorization a b hab x hx y hy
  i := h.capacityBound
  ii_W := h.weightBound
  ii_Ψ := h.interactionBound
  ii_f a b hab x hx t ht := h.factorBound a b hab x hx t (by rwa [bitWords_eq_words])

theorem pinnedNetwork_wire {g : ℕ} (N : CountingNetwork g) :
    netOracle (pinnedNetwork N) = N.wireAnswer := by
  funext q
  rcases q with ⟨a, w⟩ | (⟨a, w⟩ | (⟨⟨a, b⟩, x, y⟩ | ⟨⟨a, b⟩, w, θ⟩))
  · by_cases ha : a < g
    · by_cases hw : w.length = N.length ⟨a, ha⟩ <;>
        simp [netOracle, CountingNetwork.wireAnswer, CountingQuery.decode, ha, pinnedNetwork,
          CountingNetwork.answer, hw]
    · simp [netOracle, CountingNetwork.wireAnswer, CountingQuery.decode, ha]
  · by_cases ha : a < g
    · simp only [netOracle, CountingNetwork.wireAnswer, CountingQuery.decode, ha, dite_true,
        Option.bind_some, pinnedNetwork, CountingNetwork.answer]
      change (if w ∈ N.settings ⟨a, ha⟩ then _ else _) =
        (if (decide (w.length = N.length ⟨a, ha⟩) && N.legal ⟨a, ha⟩ w) = true then _ else _)
      simp [CountingNetwork.mem_settings]
    · simp [netOracle, CountingNetwork.wireAnswer, CountingQuery.decode, ha]
  · by_cases hab : a < g ∧ b < g
    · simp only [netOracle, CountingNetwork.wireAnswer, CountingQuery.decode, hab,
        pinnedNetwork, CountingNetwork.answer]
      change (if a ≠ b ∧ x ∈ N.settings ⟨a, hab.1⟩ ∧ y ∈ N.settings ⟨b, hab.2⟩ then _ else _) =
        (if (⟨a, hab.1⟩ : Fin g) ≠ ⟨b, hab.2⟩ ∧
          (decide (x.length = N.length ⟨a, hab.1⟩) && N.legal ⟨a, hab.1⟩ x) = true ∧
          (decide (y.length = N.length ⟨b, hab.2⟩) && N.legal ⟨b, hab.2⟩ y) = true then _ else _)
      simp [CountingNetwork.mem_settings]
    · simp [netOracle, CountingNetwork.wireAnswer, CountingQuery.decode, hab]
  · by_cases hab : a < g ∧ b < g
    · simp only [netOracle, CountingNetwork.wireAnswer, CountingQuery.decode, hab,
        pinnedNetwork, CountingNetwork.answer]
      change (if a ≠ b ∧ w ∈ N.settings ⟨a, hab.1⟩ ∧ θ ∈ words (N.capacity ⟨a, hab.1⟩ ⟨b, hab.2⟩)
        then _ else _) =
        (if (⟨a, hab.1⟩ : Fin g) ≠ ⟨b, hab.2⟩ ∧
          (decide (w.length = N.length ⟨a, hab.1⟩) && N.legal ⟨a, hab.1⟩ w) = true ∧
          θ.length = N.capacity ⟨a, hab.1⟩ ⟨b, hab.2⟩ then _ else _)
      simp [CountingNetwork.mem_settings]
    · simp [netOracle, CountingNetwork.wireAnswer, CountingQuery.decode, hab]

/-- Normalize the capacity diagonal when crossing the pinned input boundary. -/
def groupingInputOn (K : ℕ) (I : CountingMachineInput) : GroupingInput :=
  ((1, 2 * K), ((unary K, unary I.lengths.length),
    ((I.lengthBudget, I.bitBudget), (I.lengths, I.capacities.mapIdx fun i row => row.set i []))))

theorem groupingInputOn_network {g : ℕ} (N : CountingNetwork g) (K j P B : ℕ) :
    groupingInputOn K (.ofNetwork j P B N) = groupingInput 1 (2 * K) K (pinnedNetwork N) P B := by
  simp only [groupingInputOn, CountingMachineInput.ofNetwork, groupingInput, dataInput, netInput,
    pinnedNetwork, unary, List.length_ofFn, Prod.mk.injEq, true_and]
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp only [List.getElem_mapIdx, List.getElem_ofFn]
  apply List.ext_getElem (by simp)
  intro j hj hj'
  by_cases hij : i = j
  · subst j
    simp [Fin.ext_iff]
  · simp [List.getElem_set_ne hij, Fin.ext_iff, hij]

end DSPP.Sparse.CountingAdapter
