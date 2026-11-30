import DSPP

namespace DSPP.Logarithmic.Preprocess

private def oneWay {m k : Nat} (sources targets : Vector (Fin 2) k) :
    IndexedBinaryInput 2 m k where
  tails := Vector.replicate m 0
  heads := Vector.replicate m 1
  sources := sources
  targets := targets
  numerators := Vector.replicate m 1
  denominators := Vector.replicate m 2
  numerator_pos := by simp
  denominator_pos := by simp

private def emptyWithArcs := oneWay (m := 256) #v[] #v[]
private def conflictWithArcs := oneWay (m := 256) #v[0, 0] #v[1, 1]
private def unreachable := oneWay (m := 2) #v[1] #v[0]
private def reachable := oneWay (m := 2) #v[0] #v[1]

#guard emptyWithArcs.indexedBitReplay.1.isSome
#guard emptyWithArcs.slots == 257
#guard emptyWithArcs.indexedBitReplay.2 ==
  (4 * 256 + 20) * emptyWithArcs.preparedAccess + 17 * emptyWithArcs.cellWordWork
#guard conflictWithArcs.indexedBitReplay.1.isNone
#guard conflictWithArcs.indexedBitReplay.2 ==
  conflictWithArcs.preparedBitFront.2 + 16 * conflictWithArcs.cellWordWork
#guard unreachable.indexedBitReplay.1.isNone
#guard unreachable.indexedBitReplay.2 ==
  unreachable.preparedBitFront.2 + 16 * unreachable.cellWordWork

#guard match reachable.preparedBitFront.1 with
  | .ready _ _ vs _ => vs.length == 6
  | _ => false

example : reachable.indexedBitReplay.1 = reachable.solve := reachable.indexedBinaryDSPP.1

end DSPP.Logarithmic.Preprocess
