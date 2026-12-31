import LinkVolume.LinkShift

/-! Uniform Wilson perturbation bound from the four directional blocks. -/
noncomputable section
namespace LinkVolume
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1WilsonGapAlgebraU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU2GaugeMass XuGap.ActualU2APShiftPower
open XuGap.ActualU2FlatKinetic XuGap.ActualU2FlatInvertibility
open XuGap.ActualU2GWAlgebra XuGap.ActualU2PfaffianBinomial
variable {n : ℕ} [NeZero n] {U V : Config n} {A B T : Op n}
variable {k : ℕ} {μ : Fin 4} {β δ r t : ℝ}
open SeaDisk
open XuGap.ActualU1SignScalarU01
open scoped Classical
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1AdjointChordU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1MatrixSpectralU01

theorem lap_dist (μ : Fin 4) :
    ‖wilsonLap U μ - wilsonLap V μ‖ ≤ ‖shift U μ - shift V μ‖ := by
  let C := shift U μ - shift V μ
  have w : wilsonLap U μ - wilsonLap V μ = -((1/2:ℂ) • (C+star C)) := by
    dsimp [C,wilsonLap]
    rw [star_sub]
    module
  rw [w,norm_neg,norm_smul]
  have h := norm_add_le C (star C)
  rw [norm_star] at h
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by norm_num; unfold C; ring)

theorem delta_dist (μ : Fin 4) :
    ‖wilsonDiff U μ - wilsonDiff V μ‖ ≤ ‖shift U μ - shift V μ‖ := by
  let C := shift U μ - shift V μ
  have w : wilsonDiff U μ - wilsonDiff V μ = (1/2:ℂ) • (C-star C) := by
    dsimp [C,wilsonDiff]
    rw [star_sub]
    module
  rw [w,norm_smul]
  have h := norm_sub_le C (star C)
  rw [norm_star] at h
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by norm_num; unfold C; ring)

theorem wilson_dist (d : 0 ≤ δ) (e : near U δ) :
    ‖wilsonH U - wilsonH (identityConfig n)‖ ≤ 24*δ := by
  let V := identityConfig n
  rw [wilsonH,wilsonH,← mul_sub]
  apply (norm_mul_le _ _).trans
  rw [chir_size,one_mul,wilsonX,wilsonX,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ _μ : Fin 4, 6*δ) _ (by simp; linarith)
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [add_sub_add_comm,← mul_sub]
  apply (norm_add_le _ _).trans
  have a := shift_dist d e μ
  have b := norm_mul_le (liftSpin (gammaSpin μ)) (wilsonDiff U μ-wilsonDiff V μ)
  rw [spin_size,one_mul] at b
  exact (add_le_add ((lap_dist μ).trans a) (b.trans ((delta_dist μ).trans a))).trans_eq
    (by ring)

#print axioms LinkVolume.lap_dist
#print axioms LinkVolume.delta_dist
#print axioms LinkVolume.wilson_dist

end LinkVolume
end
