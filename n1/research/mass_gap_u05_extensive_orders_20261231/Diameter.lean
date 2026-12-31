import LinkVolume.Cap

/-! The omitted coordinate is Lipschitz on the cap. A cube of side one eighth of the radius fits inside a translated ball. -/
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

theorem cap_lipschitz (a : u ∈ cap) (b : v ∈ cap)
    (d : ∀ i, |vec3 u i - vec3 v i| ≤ ε) :
    |scalarPart u - scalarPart v| ≤ 6*ε := by
  have p : 1 ≤ |scalarPart u + scalarPart v| := by
    change 1/2 < scalarPart u at a
    change 1/2 < scalarPart v at b
    exact le_trans (by linarith) (le_abs_self _)
  have t : scalarPart u^2 - scalarPart v^2 = ∑ i, (vec3 v i^2 - vec3 u i^2) := by
    rw [Finset.sum_sub_distrib]
    linarith [sphere u,sphere v]
  apply (le_mul_of_one_le_left (abs_nonneg _) p).trans
  rw [← abs_mul,← sq_sub_sq,t]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _i : Fin 3, 2*ε) _ (by simp; ring_nf; exact le_rfl)
  refine Finset.sum_le_sum fun i _ => ?_
  apply (vector_squares _ _ (vec_bounded _ _) (vec_bounded _ _)).trans
  rw [abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (d i) (by norm_num)

theorem in_ball (p : 0 ≤ δ) (a : u ∈ cap) (b : v ∈ cap)
    (d : ∀ i, |vec3 u i - vec3 v i| ≤ δ/8) : ‖1-fundamental (u⁻¹*v)‖ ≤ δ := by
  apply (sq_le_sq₀ (norm_nonneg _) p).mp
  rw [chord_square]
  have t := pow_le_pow_left₀ (abs_nonneg _) (cap_lipschitz a b d) 2
  rw [sq_abs] at t
  have f (i : Fin 3) : (vec3 u i - vec3 v i)^2 ≤ (δ/8)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (d i) 2
  rw [Fin.sum_univ_three]
  linarith [f 0,f 1,f 2,sq_nonneg δ]

#print axioms LinkVolume.cap_lipschitz
#print axioms LinkVolume.in_ball

end LinkVolume
end
