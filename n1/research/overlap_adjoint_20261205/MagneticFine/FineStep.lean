import FineFrame

/-!
# Uniform Wilson commutator on every contributing magnetic configuration
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 6000

open Matrix Finset
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Slot Op SU2 Mat2 advance fundamental plaquette
  adjColor collar plaquetteWeight gammaSpin gradingSpin chir liftSpin polarity slack charge)
open XuGap.ActualU1GaugeAdmissionU01 (plaquetteGroup plaquette_group_matrix collar_chord_lt)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix adjoint_mul adjoint_inverse adjoint_unitaryL
  adjoint_unitaryR)
open scoped Matrix.L2OpNorm
variable {n : ℕ} [NeZero n] {β : ℝ} {A : Config n}
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1BlockShiftU01 XuGap.ActualU1WilsonGapAlgebraU01
open XuGap.ActualU1MatrixSpectralU01 XuGap.ActualU1PolaritySpectralU01
theorem periodic_switch (h : twistedGauge β A ≠ 0) (i j : Fin 4) (e : i < j) :
    Switch (fineShift (seam A) 1 i) (fineShift (seam A) 1 j) (1/40) := by
  unfold Switch
  simp only [periodic_block,blockShift_mul]
  rw [advancePerm_comm j i,blockShift_sub]
  refine blockShift_norm_le _ _ _ (by norm_num) ?_
  intro x
  let M := seam A (x,i) * seam A (advance x i,j)
  let N := seam A (x,j) * seam A (advance x j,i)
  have p : plaquetteGroup (seam A) x i j = M*N⁻¹ := by simp [M,N,plaquetteGroup,mul_assoc]
  have q : adMatrix M - adMatrix N =
      (adMatrix (plaquetteGroup (seam A) x i j) - 1) * adMatrix N := by
    rw [p,adjoint_mul M N⁻¹,adjoint_inverse,sub_mul,one_mul,mul_assoc,adjoint_unitaryL,mul_one]
  have r : ‖adMatrix M - adMatrix N‖ ≤ 1/40 := by
    rw [q]
    refine (norm_mul_le _ _).trans ?_
    rw [unitary_norm _ (adjoint_unitaryL N),mul_one]
    exact (lifted_adjoint h x i j e).le
  change ‖periodicFiber (seam A) i x * periodicFiber (seam A) j (advance x i) -
    periodicFiber (seam A) j x * periodicFiber (seam A) i (advance x j)‖ ≤ _
  simp only [periodicFiber,fiberColor_mul,←adjoint_mul,←fiberColor_sub]
  exact (fiberColor_norm_le _).trans r

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.periodic_switch
