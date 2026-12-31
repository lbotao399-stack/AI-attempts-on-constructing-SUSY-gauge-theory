import LinkVolume.LinkShift

/-! Upper bound and positive core for the original, unnormalized smooth plaquette collar. -/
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
open MeasureTheory XuGap.ActualU1GaugeContinuityU01
variable {c ε : ℝ} {u v : SU2} {P Q : Mat2}

theorem bump_upper (P : Mat2) : cutoffBump P ≤ 1 := by
  unfold cutoffBump
  split
  · rename_i ht
    apply Real.exp_le_one_iff.mpr
    have hp : 0 < 1-(240:ℝ)^2*(2-traceReal P) := sub_pos.mpr ht
    exact neg_nonpos.mpr (inv_nonneg.mpr hp.le)
  exact zero_le_one

theorem collar_upper (P : Mat2) : collar P ≤ 1 := by
  let f := fun v : SU2 =>
    cutoffBump (fundamental v)*cutoffBump (star P * fundamental v)
  have hc : Continuous f := (cutoffBump_continuous.comp fundamental_continuous).mul
    (cutoffBump_continuous.comp (continuous_const.mul fundamental_continuous))
  have hi : Integrable f gaugeHaar := hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace f)
  have a : ∀ v, f v ≤ (1:ℝ) :=
    fun _ => mul_le_one₀ (bump_upper _) (bump_nonnegative _) (bump_upper _)
  apply (integral_mono hi (integrable_const (1:ℝ)) a).trans
  simp

theorem collar_core :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ P : Mat2, ‖1-P‖ ≤ ε → c ≤ collar P := by
  let c := collar 1 / 2
  have a : 0 < c := half_pos collar_identity_positive
  have y : collar ⁻¹' Set.Ioi c ∈ 𝓝 (1:Mat2) :=
    collar_continuous.continuousAt (Ioi_mem_nhds (half_lt_self collar_identity_positive))
  obtain ⟨ε,p,t⟩ := Metric.mem_nhds_iff.mp y
  refine ⟨c,ε/2,a,half_pos p,fun P h => le_of_lt (t ?_)⟩
  rw [Metric.mem_ball,dist_comm,dist_eq_norm]
  exact lt_of_le_of_lt h (half_lt_self p)

#print axioms LinkVolume.bump_upper
#print axioms LinkVolume.collar_upper
#print axioms LinkVolume.collar_core

end LinkVolume
end
