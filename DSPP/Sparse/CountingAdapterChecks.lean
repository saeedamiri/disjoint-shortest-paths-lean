import DSPP.Sparse.CountingAdapterRun

namespace DSPP.Sparse.CountingAdapter

open QueryMachines

private def membershipWire : CountingQuery.Wire := .inl (0, [])

private def membershipMachine : QueryMachine CountingQuery.Wire ℤ Unit ℤ where
  σ := Option ℤ
  init _ := none
  out s := s
  step s := s
  ask _ := some membershipWire
  resume _ value := some value

private def membershipProvider (cost : ℕ) (wire : CountingQuery.Wire) : Option ℤ × ℕ :=
  if wire = membershipWire then (some 1, cost) else (none, cost)

#guard (drive membershipMachine (membershipProvider 0) 1 none {}).map
  (fun (v, p) => (v, p.operations, p.stateSize, p.queryPrice)) == some (1, 1, 3, 1)

#guard (drive membershipMachine (membershipProvider 9) 1 none {}).map
  (fun (v, p) => (v, p.operations, p.stateSize, p.queryPrice)) == some (1, 9, 3, 9)

#guard (drive membershipMachine (membershipProvider 1) 0 none {}).isNone

#guard (drive membershipMachine (fun _ => (none, 3)) 1 none {}).isNone

#print axioms drive_within
#print axioms drive_value_congr

end DSPP.Sparse.CountingAdapter
