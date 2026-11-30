import DSPP.Sparse.TableCounter
import DSPP.Sparse.TableWitness

namespace DSPP.Sparse

private def twoPorts (agree : Bool) : EndpointQuery 2 1 2 where
  ports _ := [0]
  localAccept a loc := loc 0 == some (if a = 0 || agree then 0 else 1)

example : EndpointCounter.direct (twoPorts true) = 1 := by decide
example : EndpointCounter.direct (twoPorts false) = 0 := by decide

private def endpointCheck (ds : List (Demand (Fin 2) 1)) : Bool :=
  validEndpoints {0, 1} ds

example : endpointCheck [] = true := by decide
example : endpointCheck [(0, 0, 0), (0, 1, 1)] = true := by decide
example : endpointCheck [(0, 0, 0), (0, 0, 0)] = false := by decide
example : endpointCheck [(0, 0, 1), (0, 1, 1)] = false := by decide

end DSPP.Sparse
