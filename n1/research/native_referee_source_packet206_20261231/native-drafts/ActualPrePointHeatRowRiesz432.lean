import ActualPrePointStrictKernel432
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Exact promotion of actual bounded TWO-SIDED point forms to
bounded rows by Riesz. These forms come from the compact spatial
delta primitive and the actual cone heat estimate; no unheated
point operator is asserted. Linearity in the physical label
follows from exact common matrix elements, not a refit. -/
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Complex
open scoped InnerProductSpace
noncomputable section
variable {V H : Type} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev HeatForm (H : Type) [AddCommGroup H] [Module ℂ H] :=
  H→ₛₗ[starRingEnd ℂ] (H→ₗ[ℂ] ℂ)

/-- Realized row of one actual bounded two-sided form. -/
theorem actualTwoSidedHeatRow (F : HeatForm H) (C : ℝ) (hC : 0≤C)
    (bound : ∀ x y,‖F x y‖≤C*‖x‖*‖y‖) :
    ∃ B : BoundedRow H,
      (∀ x y,⟪x,B y⟫_ℂ=F x y) ∧ (∀ y,‖B y‖≤C*‖y‖) := by
  let L0 (y : H) : H→ₗ[ℂ] ℂ :=
    { toFun := fun x=>conj (F x y)
      map_add' := by intro x z; simp [map_add]
      map_smul' := by
        intro a x
        simp [map_smulₛₗ,starRingEnd_apply,Complex.conj_conj,smul_eq_mul] }
  have hL (x y : H) : ‖L0 y x‖≤(C*‖y‖)*‖x‖ := by
    change ‖conj (F x y)‖≤_
    rw [Complex.norm_conj]
    exact (bound x y).trans_eq (by ring)
  let L (y : H) : H→L[ℂ] ℂ := (L0 y).mkContinuous (C*‖y‖) (fun x=>hL x y)
  let B0 (y : H) := (InnerProductSpace.toDual ℂ H).symm (L y)
  have hread (x y : H) : ⟪x,B0 y⟫_ℂ=F x y := by
    rw [←inner_conj_symm]
    change conj ⟪(InnerProductSpace.toDual ℂ H).symm (L y),x⟫_ℂ=_
    rw [InnerProductSpace.toDual_symm_apply]
    change conj (conj (F x y))=F x y
    exact Complex.conj_conj _
  have hB (y : H) : ‖B0 y‖≤C*‖y‖ := by
    change ‖(InnerProductSpace.toDual ℂ H).symm (L y)‖≤_
    rw [LinearIsometryEquiv.norm_map]
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (norm_nonneg _))
    exact fun x=>hL x y
  let B : H→ₗ[ℂ] H :=
    { toFun := B0
      map_add' := by
        intro y z
        apply ext_inner_left ℂ
        intro x
        rw [inner_add_right,hread,hread,hread,map_add]
      map_smul' := by
        intro c y
        apply ext_inner_left ℂ
        intro x
        rw [inner_smul_right,hread,hread,map_smul] }
  exact ⟨B.mkContinuous C hB,hread,hB⟩

/-- For the actual fixed δ heat-form family, linearity in labels
survives the unique Riesz promotion. This is the bounded field
row A used in the physical ordered strict-time kernel. -/
theorem actualHeatLabelRows
    (F : V→ₗ[ℂ] HeatForm H)
    (bound : ∀ v,∃ C≥0,∀ x y,‖F v x y‖≤C*‖x‖*‖y‖) :
    ∃ A : V→ₗ[ℂ] BoundedRow H,∀ v x y,⟪x,A v y⟫_ℂ=F v x y := by
  classical
  choose C hC hbound using bound
  choose B hread hnorm using fun v=>actualTwoSidedHeatRow (F v) (C v) (hC v) (hbound v)
  let A : V→ₗ[ℂ] BoundedRow H :=
    { toFun := B
      map_add' := by
        intro v w
        ext y
        apply ext_inner_left ℂ
        intro x
        rw [ContinuousLinearMap.add_apply,inner_add_right,hread,hread,hread,map_add]
      map_smul' := by
        intro c v
        ext y
        apply ext_inner_left ℂ
        intro x
        rw [ContinuousLinearMap.smul_apply,inner_smul_right,hread,hread,map_smul] }
  exact ⟨A,hread⟩

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualTwoSidedHeatRow
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualHeatLabelRows
