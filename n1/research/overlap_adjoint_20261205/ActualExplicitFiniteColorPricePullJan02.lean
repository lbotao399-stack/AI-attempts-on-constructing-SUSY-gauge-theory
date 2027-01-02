import ActualOldResolvedWickCommonChart432
import ActualCorrectedSelectedPostGraphPricesJan02

/-! Exact finite selected physical color-component price pulled
back from the actual countable block-label majorant. No new
summation, factor three, endpoint multiplicity, or numerical
master evaluation occurs here. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open OriginalActualCompletePathMatrix948
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section

theorem actualExplicitColorBlockEntryNormJan02 (A:ActualColorBlock)(i j:Fin 3):
    ‖A i j‖≤‖A‖:=by
  classical
  let e:EuclideanSpace ℂ (Fin 3):=EuclideanSpace.single j 1
  have hn:‖e‖=1:=by simp [e]
  let v:EuclideanSpace ℂ (Fin 3):=(EuclideanSpace.equiv _ _).symm (A *ᵥ e)
  have hv:‖v‖≤‖A‖:=by
    dsimp [v]
    simpa [hn] using A.l2_opNorm_mulVec e
  have hi: v i=A i j:=by
    change (A *ᵥ e) i=_
    simp [e,Matrix.mulVec_single_one]
  calc
    ‖A i j‖ = ‖v i‖:=congrArg norm hi.symm
    _≤‖v‖:=PiLp.norm_apply_le v i
    _≤‖A‖:=hv

variable {I J K Q Read:Type}
variable (A B:ActualCountableColorPath I J Read)
variable (shape:∀i j,A.Path i j≃B.Path i j)
variable (keep:∀i j,Finset (A.Path i j))
variable (f:K≃I×Fin 3)(g:Q≃J×Fin 3)
variable (p:ActualColorLabelMajorantJan02 B)

def actualExplicitFiniteColorWeightedPriceJan02
    (i:K)(j:Q)(r:(actualOldResolvedColorPath432 A keep f g).bank.Path i j):ℝ:=
  p.price (f i).1 (g j).1 (shape _ _ r.val) * A.weight (f i).1 (g j).1 r.val

theorem actualExplicitFiniteColorWeightedPriceNonnegJan02
    (i:K)(j:Q)(r:(actualOldResolvedColorPath432 A keep f g).bank.Path i j):
    0≤actualExplicitFiniteColorWeightedPriceJan02 A B shape keep f g p i j r:=
  mul_nonneg (p.nonneg _ _ _) (A.weight_nonneg _ _ _)

theorem actualExplicitFiniteColorWeightedPriceBoundJan02
    (i:K)(j:Q)(r:(actualOldResolvedColorPath432 A keep f g).bank.Path i j):
    ‖(actualOldResolvedColorChartPath432 A B shape keep f g).bank.coef i j r‖*
      (actualOldResolvedColorPath432 A keep f g).bank.weight i j r≤
      actualExplicitFiniteColorWeightedPriceJan02 A B shape keep f g p i j r:=by
  change ‖B.coeff (f i).1 (g j).1 (shape _ _ r.val) (f i).2 (g j).2‖*
      A.weight (f i).1 (g j).1 r.val≤_
  apply mul_le_mul_of_nonneg_right _ (A.weight_nonneg _ _ _)
  exact (actualExplicitColorBlockEntryNormJan02 _ _ _).trans (p.bound _ _ _)
end
end Step17Source.Occupied.Marked
