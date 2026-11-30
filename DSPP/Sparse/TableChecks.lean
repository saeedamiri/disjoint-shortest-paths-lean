import DSPP.Sparse.TableAssignment
import DSPP.Sparse.TablePattern

namespace DSPP.Sparse

private def twoPorts (agree : Bool) : EndpointQuery 2 1 2 where
  ports _ := [0]
  localAccept a loc := loc 0 == some (if a = 0 || agree then 0 else 1)

example : EndpointCounter.direct (twoPorts true) = 1 := by decide
example : EndpointCounter.direct (twoPorts false) = 0 := by decide
example : ((twoPorts true).recoverAssignment EndpointCounter.direct).map (fun z => z 0) = some 0 := by decide
example : ((twoPorts false).recoverAssignment EndpointCounter.direct).isSome = false := by decide

private def endpointCheck (ds : List (Demand (Fin 2) 1)) : Bool :=
  validEndpoints {0, 1} ds

example : endpointCheck [] = true := by decide
example : endpointCheck [(0, 0, 0), (0, 1, 1)] = true := by decide
example : endpointCheck [(0, 0, 0), (0, 0, 0)] = false := by decide
example : endpointCheck [(0, 0, 1), (0, 1, 1)] = false := by decide

private def terminal : Demand (Fin 3) 1 := (0, 0, 2)

private def threeChildren : List (Finset (Fin 3)) := [{0}, {1}, {2}]

private def threeWay : CrossingPattern (Fin 3) 1 := [(terminal, {0}, {1}), (terminal, {1}, {2})]

example : threeWay.check [terminal] threeChildren 1 = true := by decide
example : threeWay.check [terminal] threeChildren 0 = false := by decide
example : (CrossingPattern.check threeWay.reverse [terminal] threeChildren 1) = false := by decide
example : (threeWay.ports {1}).length = 2 := by decide

end DSPP.Sparse
