import Step05ActualPaperTransportDelta432
import ActualFirstVariableSameXBank432
import Mathlib.Tactic

/-! Exact same-label actual grouped graph and rooted log difference.
Retain both original raw and coarse canonical path reads. This is
the deterministic per-key Δ bound; summability and actual measured
higher-rate row budgets remain source hypotheses. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeAdjointPathLipschitz851
open Matrix MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {N M:ℕ+}{Read:Type}

private theorem actualGraphColorDifferenceAlgebra432
    (Rplus Rminus F Aplus Aminus:ActualColorBlock):
    (Rplus-F*Aplus)-(Rminus-F*Aminus)=
      (Rplus-Rminus)-F*(Aplus-Aminus):=by noncomm_ring

theorem actualGraphColorDifferenceBound432
    (Rplus Rminus F:ActualColorBlock)(U V:Paper.GaugeField M)
    (x:Paper.Lattice M)(q:List XuGap.ActualNativeSignedRootedPredictor851.Step)
    (ε:ℝ)(hε:0≤ε)
    (hread:∀e∈actualOccupiedPaperReadList x q,
      ‖Paper.adjoint (U e)-Paper.adjoint (V e)‖≤ε):
    ‖(Rplus-F*Paper.adjoint (actualOccupiedPaperTransport U x q))-
      (Rminus-F*Paper.adjoint (actualOccupiedPaperTransport V x q))‖≤
      ‖Rplus-Rminus‖+‖F‖*(q.length*ε):=by
  rw [actualGraphColorDifferenceAlgebra432]
  exact (norm_sub_le _ _).trans (add_le_add (le_refl _)
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      (actualOccupiedPaperTransportDelta432 U V x q ε hε hread) (norm_nonneg _))))

theorem actualGroupedOutputGraphCoefficientDelta432
    (raw flat:ActualCountableColorPath (SpinSite M) (SpinSite M) Read)
    (plus minus:∀i j,raw.Path i j→ActualColorBlock)
    (shape:∀i j,raw.Path i j≃flat.Path i j)
    (L:ℕ)(U V:Paper.GaugeField M)
    (readC:(Paper.Lattice M×Fin 4)→List Read)(a:ℝ)
    (i j:SpinSite M)(p:raw.Path i j)(ε:ℝ)(hε:0≤ε)
    (hread:∀e∈actualOccupiedPaperReadList i.1
      (canonicalRoute (fun μ=>raw.lift i j p μ/(L:ℤ))),
      ‖Paper.adjoint (U e)-Paper.adjoint (V e)‖≤ε):
    ‖(actualColorGroupedOutputGraph {raw with coeff:=plus} flat shape L U readC a).coeff i j p-
      (actualColorGroupedOutputGraph {raw with coeff:=minus} flat shape L V readC a).coeff i j p‖≤
      ‖plus i j p-minus i j p‖+‖flat.coeff i j (shape i j p)‖*
        ((canonicalRoute (fun μ=>raw.lift i j p μ/(L:ℤ))).length*ε):=
  actualGraphColorDifferenceBound432 (plus i j p) (minus i j p)
    (flat.coeff i j (shape i j p)) U V i.1 _ ε hε hread

theorem actualColorTraceOpBound432 (A:ActualColorBlock):
    ‖Matrix.trace A‖≤3*‖A‖:=by
  unfold Matrix.trace
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (fun i _=>matrixEntryL2Bound A i i)).trans_eq (by norm_num))

/-- Exact same-root log difference with the common flat reference
cancelled. The scalar contour factors and minus/half are original. -/
theorem actualRootLogCommonFlatCancel432 {I:Type}
    (plus minus flat:ActualRootContourPathFamily I Read)
    (shapePM:∀i,(plus.bank 0).Path i i≃(minus.bank 0).Path i i)
    (shapePF:∀i,(plus.bank 0).Path i i≃(flat.bank 0).Path i i)
    (shapeMF:∀i,(minus.bank 0).Path i i≃(flat.bank 0).Path i i)
    (hMatch:∀i p,shapePF i p=shapeMF i (shapePM i p))
    (lo hi:ℝ)(i:I)(p:(plus.bank 0).Path i i):
    actualRootLogPathDifference plus flat shapePF lo hi i p-
      actualRootLogPathDifference minus flat shapeMF lo hi i (shapePM i p)=
        actualRootLogPathCoeff plus lo hi i p-
        actualRootLogPathCoeff minus lo hi i (shapePM i p):=by
  unfold actualRootLogPathDifference
  rw [hMatch]
  abel

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualGroupedOutputGraphCoefficientDelta432
#print axioms Step17Source.Occupied.Marked.actualRootLogCommonFlatCancel432
