import DSPP.Sparse.CountingProvider

namespace DSPP.Sparse.CountingProvider

private def fixture (width : ℕ) (present : Bool) : PreparedQueries 1 1 2 1 1 2 :=
  let child : EncodedChild 1 1 1 := ⟨#v[true], [0], [(0, .tail 0, .head 0)]⟩
  let rows := if present then EncodedRowTrie.empty.insert [true, true] else .empty
  let factors : EncodedFactors 1 1 2 1 1 := ⟨#v[(0, 0)], #v[#v[true]], #v[child, child], rows, []⟩
  PreparedQueries.ofFactors factors #v[0, 1] width

private def wireCases : List (CountingQuery.Wire × Option ℤ) :=
  [(.inl (0, [false]), some 1), (.inl (1, [true]), some 0), (.inl (0, []), none), (.inl (2, [false]), none),
   (.inr (.inl (0, [false])), some 1), (.inr (.inl (0, [true])), none),
   (.inr (.inr (.inl ((0, 1), [false], [false]))), some 1),
   (.inr (.inr (.inl ((0, 0), [false], [false]))), none),
   (.inr (.inr (.inr ((0, 1), [false], [false]))), some 1),
   (.inr (.inr (.inr ((0, 1), [false], [true]))), some 0),
   (.inr (.inr (.inr ((0, 1), [false], []))), none)]

#guard wireCases.all (fun (wire, expected) => answer (encode (fixture 1 true), wire) == expected)

#guard wireCases.all (fun (wire, _) => answer (encode (fixture 1 true), wire) == ((fixture 1 true).wire 4 wire).1)

#guard answer (encode (fixture 1 false), .inr (.inl (0, [false]))) == some 0

#guard answer (encode (fixture 0 true), .inr (.inr (.inr ((0, 1), [], [])))) == some 1

end DSPP.Sparse.CountingProvider
