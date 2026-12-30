import WardDag.Model

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

open Ward

/-- **T1.** `SL(2,ℂ)` with the topology of `Defs` is a locally compact second countable topological group.
Depends: nothing. Needed as instances by the glue lemma. -/
def Ward.GroupFacts : Prop :=
  IsTopologicalGroup SL2 ∧ LocallyCompactSpace SL2 ∧ SecondCountableTopology SL2

end GoT
