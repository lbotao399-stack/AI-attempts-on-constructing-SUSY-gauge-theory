import Su2Joint.Embedding

/-! Naturality of the centered Gaussian in its retained exterior generators. The noise covariance remains fixed. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

open CliffordAlgebra
variable {I J K : Type} (T : Test J →ₗ[ℂ] Test K)

def retained (n : ℕ) (T : Test J →ₗ[ℂ] Test K) : Split n J →ₗ[ℂ] Split n K :=
  (LinearMap.fst ℂ _ _).prod (T.comp (LinearMap.snd ℂ _ _))

theorem change_retained (p : Polynomial n J) :
    changeForm (cov_skew n K) (ExteriorAlgebra.map (retained n T) p) =
      ExteriorAlgebra.map (retained n T) (changeForm (cov_skew n J) p) := by
  induction p using CliffordAlgebra.left_induction with
  | algebraMap z =>
    rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
      map_smul,changeForm_one,map_smul,changeForm_one,map_smul,map_one]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | ι_mul a u ha =>
    rw [map_mul (ExteriorAlgebra.map (retained n T)),ExteriorAlgebra.map_apply_ι,
      changeForm_ι_mul,changeForm_ι_mul,ha,map_sub,map_mul (ExteriorAlgebra.map (retained n T)),
      ExteriorAlgebra.map_apply_ι,delete_linear]
    rfl

theorem expect_retained (p : Polynomial n J) :
    expectation n K (ExteriorAlgebra.map (retained n T) p) =
      ExteriorAlgebra.map T (expectation n J p) := by
  simp only [expectation,LinearMap.comp_apply,AlgHom.toLinearMap_apply,change_retained,
    ← AlgHom.comp_apply,ExteriorAlgebra.map_comp_map]
  rfl

theorem gaussian_natural (A : Test I →ₗ[ℂ] Split n J) (p : Bra I) :
    ExteriorAlgebra.map T (gaussianMap A p) =
      gaussianMap ((retained n T).comp A) p := by
  change ExteriorAlgebra.map T (expectation n J (ExteriorAlgebra.map A p)) =
    expectation n K (ExteriorAlgebra.map ((retained n T).comp A) p)
  rw [← expect_retained,← AlgHom.comp_apply,ExteriorAlgebra.map_comp_map]

theorem gaussian_precompose {F : Type} (A : Test I →ₗ[ℂ] Split n J)
    (B : Test F →ₗ[ℂ] Test I) (p : Bra F) :
    gaussianMap A (ExteriorAlgebra.map B p) = gaussianMap (A.comp B) p := by
  simp only [gaussianMap,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    ← AlgHom.comp_apply,ExteriorAlgebra.map_comp_map]

end XuGap.Su2Construction.Joint
end
