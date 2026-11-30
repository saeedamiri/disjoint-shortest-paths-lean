import DSPP.Logarithmic.PreprocessBinary

namespace DSPP.Logarithmic.Preprocess

private def sampleWeights (u v : Fin 4) : Option ℕ :=
  if (u, v) = (0, 1) then some 7
  else if (u, v) = (0, 2) then some 15
  else if (u, v) = (1, 2) then some 4
  else if (u, v) = (3, 1) then some 6
  else none

private def sampleSource (i : Fin 2) : Fin 4 := if i = 0 then 0 else 3
private def sampleSink (i : Fin 2) : Fin 4 := if i = 0 then 2 else 1
private def sample := prepare sampleWeights sampleSource sampleSink

example : getDistance sample.table 0 2 = some 11 := by decide
example : getDistance sample.table 2 0 = none := by decide
example : getDistance sample.table 3 3 = some 0 := by decide
example : sample.inD 0 0 1 = true ∧ sample.inD 0 0 2 = false := by decide
example : sample.reachable = true := by decide
example : (prepare sampleWeights sampleSource (fun _ => 0)).reachable = false := by decide
example : sample.coordinate 1 0 = 2 ∧ sample.coordinate 1 1 = -2 := by decide

private def sampleBinaryWeights : BinaryWeights (Fin 3) where
  num e := if e = 0 then 4 else if e = 1 then 3 else 1
  den e := if e = 1 then 2 else 1
  num_pos e := by fin_cases e <;> decide
  den_pos e := by fin_cases e <;> decide

private def sampleIndex : DirectedInput.Vertex (Fin 2) 1 ≃ Fin 6 :=
  (Equiv.sumCongr (Equiv.refl (Fin 2)) finSumFinEquiv).trans finSumFinEquiv

private def sampleBinary := prepareBinary sampleBinaryWeights (fun _ => 0)
  (fun e => if e = 2 then 0 else 1) (fun _ : Fin 1 => 0) (fun _ => 1)
  sampleIndex (List.finRange 3)

example :
    ArcScan.lookup sampleIndex sampleBinary.labels (DirectedInput.core 0) (DirectedInput.core 1) =
      some (DirectedInput.baseArc 1) := by decide

example : sampleBinary.weight (sampleIndex (DirectedInput.core 0)) (sampleIndex (DirectedInput.core 0)) =
    none := by decide

example :
    getDistance sampleBinary.data.table
      (sampleIndex (DirectedInput.source (DirectedInput.originalPair (0 : Fin 1))))
      (sampleIndex (DirectedInput.sink (DirectedInput.originalPair (0 : Fin 1)))) =
      some 5 := by decide

end DSPP.Logarithmic.Preprocess
