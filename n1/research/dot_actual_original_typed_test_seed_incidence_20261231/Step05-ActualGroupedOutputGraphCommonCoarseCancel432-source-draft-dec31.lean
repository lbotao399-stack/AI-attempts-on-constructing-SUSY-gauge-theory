import Step05ActualGroupedGraphRootLogCoefficientDelta432

/-! Exact actual same-output held chart: same Ustar, same actual
Gout and z, same physical coarse canonical route. The joined flat
transport coefficient cancels, not just bounded by another delta.
Actual fine/KT raw graph difference remains. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open Matrix
variable {M:ℕ+}{Read:Type}

theorem actualGroupedOutputGraphCommonCoarseCancel432
    (raw flat:ActualCountableColorPath (SpinSite M) (SpinSite M) Read)
    (plus minus:∀i j,raw.Path i j→ActualColorBlock)
    (shape:∀i j,raw.Path i j≃flat.Path i j)
    (L:ℕ)(Ustar:Paper.GaugeField M)
    (readC:(Paper.Lattice M×Fin 4)→List Read)(a:ℝ)
    (i j:SpinSite M)(p:raw.Path i j):
    (actualColorGroupedOutputGraph {raw with coeff:=plus} flat shape L Ustar readC a).coeff i j p-
      (actualColorGroupedOutputGraph {raw with coeff:=minus} flat shape L Ustar readC a).coeff i j p=
      plus i j p-minus i j p:=by
  unfold actualColorGroupedOutputGraph
  dsimp
  abel

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualGroupedOutputGraphCommonCoarseCancel432
