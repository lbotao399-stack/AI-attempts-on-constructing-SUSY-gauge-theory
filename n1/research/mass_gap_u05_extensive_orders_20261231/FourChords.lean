import LinkVolume.Collar

/-! Control of each plaquette and a common one-face estimate for all nonnegative couplings. -/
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

theorem chord_mul (u v : SU2) : ‖1-fundamental (u*v)‖ ≤
    ‖1-fundamental u‖+‖1-fundamental v‖ := by
  rw [fund_mul,show 1-fundamental u*fundamental v =
    (1-fundamental u)+fundamental u*(1-fundamental v) by rw [mul_sub,mul_one]; abel]
  apply (norm_add_le _ _).trans
  refine add_le_add le_rfl ((norm_mul_le _ _).trans_eq ?_)
  rw [fund_norm_one,one_mul]

theorem chord_inv (u : SU2) : ‖1-fundamental u⁻¹‖ = ‖1-fundamental u‖ := by
  rw [fund_inv,show 1-star (fundamental u) = star (1-fundamental u) by
    rw [star_sub,star_one],norm_star]

theorem four_chords (e : near U δ) (x : Site n) (μ ν : Fin 4) :
    ‖1-plaquette U x μ ν‖ ≤ 4*δ := by
  rw [← plaquette_group_matrix,plaquetteGroup]
  have i (l : Link n) : ‖1-fundamental (U l)⁻¹‖ ≤ δ := by rw [chord_inv]; exact e l
  have j (u v w z : SU2) : ‖1-fundamental (u*v*w*z)‖ ≤
      ‖1-fundamental u‖+‖1-fundamental v‖+‖1-fundamental w‖+‖1-fundamental z‖ :=
    (chord_mul _ _).trans (add_le_add ((chord_mul _ _).trans
      (add_le_add (chord_mul _ _) le_rfl)) le_rfl)
  exact (j _ _ _ _).trans ((add_le_add (add_le_add (add_le_add (e _) (e _)) (i _))
    (i _)).trans_eq (by ring))

theorem face_window (a : 0 ≤ β) (p : 0 ≤ c) (b : c ≤ collar (fundamental u))
    (d : ‖1-fundamental u‖ ≤ 4*δ) :
    Real.exp (β-8*β*δ^2)*c ≤ plaquetteWeight β (fundamental u) := by
  apply mul_le_mul _ b p (Real.exp_nonneg _)
  apply Real.exp_le_exp.mpr
  have e := pow_le_pow_left₀ (norm_nonneg _) d 2
  rw [fundamental_chord_sq] at e
  linarith [mul_le_mul_of_nonneg_left e a]

theorem face_upper (a : 0 ≤ β) (u : SU2) :
    plaquetteWeight β (fundamental u) ≤ Real.exp β := by
  unfold plaquetteWeight
  apply (mul_le_of_le_one_right (Real.exp_nonneg _) (collar_upper _)).trans
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left (fundamental_trace_le u) a]

#print axioms LinkVolume.chord_mul
#print axioms LinkVolume.chord_inv
#print axioms LinkVolume.four_chords
#print axioms LinkVolume.face_window
#print axioms LinkVolume.face_upper

end LinkVolume
end
