import DSPP.Sparse.EncodedFactors
import DSPP.Sparse.TableAssignment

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
