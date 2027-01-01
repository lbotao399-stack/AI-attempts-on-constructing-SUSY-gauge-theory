import SeaMeasured.Gram

/-! Row unitarity in the actual three-dimensional adjoint representation. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMeasured

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
variable {n : ℕ} [NeZero n] {x y : Site n} (p : Walk x y)
variable (i : Fin 4) (b : Fin 3) (α : ℂ)
omit [NeZero n] in
theorem colour_unit (g : SU2) (b : Fin 3) : ∑ j : Fin 3, ‖adMatrix g b j‖^2 = 1 := by
  have h := congrArg (fun A : Mat3 => A b b) (adjoint_unitaryR g)
  simp only [Matrix.mul_apply,Matrix.star_apply,Matrix.one_apply_eq] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one,← h]
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self,mul_comm]
  rfl

omit [NeZero n] in
theorem row_norm (A : Mat3) (y : Site n) (i : Fin 4) (b : Fin 3) :
    ‖col (slotRow y i b A)‖^2 = ∑ c : Fin 3, ‖A b c‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2 _ (col (slotRow y i b A))]
  change (∑ j : Slot n, ‖slotRow y i b A j‖^2) = _
  rw [Fintype.sum_prod_type,Finset.sum_eq_single_of_mem y (Finset.mem_univ _)]
  · rw [Fintype.sum_prod_type,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [slotRow]
    · intro k _ e
      simp [slotRow,Ne.symm e]
  · intro z _ e
    simp [slotRow,e]

theorem rotated_norm (U : Config n) : ‖col (α • SeaRoots.segment p i b U)‖ = ‖α‖ := by
  have e : col (α • SeaRoots.segment p i b U) = α • col (SeaRoots.segment p i b U) := rfl
  have h : ‖col (SeaRoots.segment p i b U)‖^2 = 1 := by
    rw [SeaRoots.segment,row_norm]
    simp only [Matrix.smul_apply,smul_eq_mul,norm_mul,boundary_unit,one_mul,colour_unit]
  rw [e,norm_smul,show ‖col (SeaRoots.segment p i b U)‖ = 1 by nlinarith [norm_nonneg (col (SeaRoots.segment p i b U))],mul_one]

#print axioms XuGap.SeaMeasured.colour_unit
#print axioms XuGap.SeaMeasured.row_norm
#print axioms XuGap.SeaMeasured.rotated_norm

end XuGap.SeaMeasured
