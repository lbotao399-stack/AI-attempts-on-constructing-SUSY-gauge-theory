import FineStep

/-!
# The fine magnetic Wilson square and the actual sign on gauge support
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
open XuGap.ActualU1PolarityConvergenceU01
variable (h : twistedGauge β A ≠ 0)
include h in
theorem fine_wilson_bounds :
    ‖slack (fineKernel (seam A) 1)‖ ≤ 1023/1024 ∧
    ‖fineKernel (seam A) 1‖^2 ≤ 199/4 := by
  let W := magneticFrame (seam A)
  have a := W.H_square_error (e:=1/40) (periodic_switch h)
  let E := W.H^2 - 1 - W.gramSum
  have u : W.H^2 = 1 + W.gramSum + E := by unfold E; abel
  have b : ‖E‖ ≤ 3/4 := by
    change ‖E‖ ≤ 30*(1/40:ℝ) at a
    linarith only [a]
  refine ⟨slack_norm_from_gram W.H W.gramSum E W.gramSum_psd W.gramSum_norm b u,?_⟩
  have k := (norm_add_le (1+W.gramSum) E).trans
    (add_le_add (norm_add_le 1 W.gramSum) b)
  rw [norm_one] at k
  have t := Matrix.l2_opNorm_conjTranspose_mul_self W.H
  change ‖star W.H * W.H‖ = ‖W.H‖ * ‖W.H‖ at t
  rw [W.H_star,←pow_two,←pow_two] at t
  change ‖W.H‖^2 ≤ 199/4
  rw [←t,u]
  linarith only [k,W.gramSum_norm]

include h in
theorem fine_wilson_spectrum (i : Slot n) :
    ((magnetic_hermitian (seam A)).eigenvalues i)^2 ∈ Set.Icc (1/4:ℝ) (199/4) := by
  have c := fine_wilson_bounds h
  refine ⟨hermitian_gap_from_slack _ _ c.1 i,?_⟩
  rw [←sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (eigen_abs_le_norm _ _ i) 2).trans c.2

include h in
theorem magnetic_polarity :
    polarity (fineKernel (seam A) 1) =
      spec (magnetic_hermitian (seam A)).eigenvectorUnitary.val
        (fun i => if 0 < (magnetic_hermitian (seam A)).eigenvalues i then 1 else -1) :=
  spectral_series_identity _ _ (fine_wilson_bounds h).1 fun i =>
    (fine_wilson_spectrum h i).2.trans (by norm_num)

include h in
theorem magnetic_sign_laws :
    let T := polarity (fineKernel (seam A) 1)
    T*T = 1 ∧ star T = T := by
  intro T
  let V := (magnetic_hermitian (seam A)).eigenvectorUnitary
  let d := fun i => if 0 < (magnetic_hermitian (seam A)).eigenvalues i then (1:ℝ) else -1
  have hd : d*d = 1 := by ext i; simp [d]; split <;> simp
  unfold T
  rw [magnetic_polarity h, spec_mul V.val V.property.1 d d,hd,spec_one V.val V.property.2]
  refine ⟨rfl,?_⟩
  unfold spec
  rw [Matrix.star_mul,Matrix.star_mul,star_star,Matrix.star_eq_conjTranspose (Matrix.diagonal _),
    Matrix.diagonal_conjTranspose]
  have t (f : Slot n → ℝ) : star (fun i => (f i:ℂ)) = fun i => (f i:ℂ) := by
    funext i
    simp
  rw [t,mul_assoc]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.fine_wilson_bounds
#print axioms XuGap.MagneticGrid.fine_wilson_spectrum
#print axioms XuGap.MagneticGrid.magnetic_polarity
#print axioms XuGap.MagneticGrid.magnetic_sign_laws
