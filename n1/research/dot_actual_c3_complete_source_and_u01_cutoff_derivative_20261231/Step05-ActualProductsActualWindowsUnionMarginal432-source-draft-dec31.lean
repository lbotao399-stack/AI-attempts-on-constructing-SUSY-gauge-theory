import ActualLemma11UsedMarginalExtraction432
import Step05ActualProductsUsedUnionMarginalGeometry432

/-! Use the original ACTUAL Windows restriction, not replacement
covariance: first joined used union, then the true A subset.
Full active set/physical row bank/own patches unchanged. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.Sprint19 XuGap
open Matrix MeasureTheory
open scoped BigOperators Matrix
variable {I G R:Type}[Fintype I][DecidableEq I][DecidableEq G][Fintype R]

def actualProductsUnionPartA432 (A B:Finset I):Finset (actualProductsUsedUnion432 A B):=
  Finset.univ.filter (fun u=>u.val∈A)

def actualProductsUnionPartAEquiv432 (A B:Finset I):
    actualProductsUnionPartA432 A B≃A where
  toFun x:=⟨x.val.val,(Finset.mem_filter.mp x.property).2⟩
  invFun x:=⟨actualProductsUsedEmbedA432 A B x,by
    simp [actualProductsUnionPartA432,actualProductsUsedEmbedA432,x.property]⟩
  left_inv x:=by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv x:=by rfl

theorem actualProductsNestedUsedWindowCov432
    (w:Windows I G)(rows:Rows G R)(A B:Finset I):
    (actualUsedCoordinateWindow
      (actualUsedCoordinateWindow w (actualProductsUsedUnion432 A B))
      (actualProductsUnionPartA432 A B)).cov rows=
      ((actualUsedCoordinateWindow w A).cov rows).submatrix
        (actualProductsUnionPartAEquiv432 A B) (actualProductsUnionPartAEquiv432 A B):=by
  ext i j
  rfl

theorem actualProductsNestedUsedWindowMean432
    (w:Windows I G)(rows:Rows G R)(A B:Finset I)
    (i:actualProductsUnionPartA432 A B):
    (actualUsedCoordinateWindow
      (actualUsedCoordinateWindow w (actualProductsUsedUnion432 A B))
      (actualProductsUnionPartA432 A B)).mean rows i=
      (actualUsedCoordinateWindow w A).mean rows (actualProductsUnionPartAEquiv432 A B i):=by
  rfl

/-- Exact actual normalized union marginal in the original
physical used window coordinates; RHS is the nested same actual
window covariance (exactly A after its coordinate equivalence).
Original complex factor and unused shift unchanged. -/
theorem actualProductsActualWindowsUnionMarginal432
    (w:Windows I G)(rows:Rows G R)(A B:Finset I)(hCov:(w.cov rows).PosDef)
    (b:ℂ)(hb:0<b.re)(x:actualProductsUnionPartA432 A B→ℝ):
    let U:=actualProductsUsedUnion432 A B
    let V:=actualProductsUnionPartA432 A B
    let wU:=actualUsedCoordinateWindow w U
    (∫ y:{i:U // i∉V}→ℝ,
      actualComplexDensity (wU.cov rows)⁻¹ b
        (Sum.elim x y∘(actualUsedUnusedEquiv V).symm))=
      actualComplexDensity
        (((actualUsedCoordinateWindow w A).cov rows).submatrix
          (actualProductsUnionPartAEquiv432 A B)
          (actualProductsUnionPartAEquiv432 A B))⁻¹ b x:=by
  dsimp only
  let U:=actualProductsUsedUnion432 A B
  let V:=actualProductsUnionPartA432 A B
  let wU:=actualUsedCoordinateWindow w U
  have hU:(wU.cov rows).PosDef:=originalSelectedCovariancePD944 (w.cov rows) hCov
    ⟨Subtype.val,Subtype.val_injective⟩
  rw [actualUsedMarginalFromFullWindows wU rows V hU b hb x,
    actualProductsNestedUsedWindowCov432]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualProductsActualWindowsUnionMarginal432
