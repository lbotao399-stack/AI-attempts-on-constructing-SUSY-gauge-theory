import Su2Scalar.Orientation
import Su2Spatial.VacuumBounds

/-! The spectral circle gives the same sharp massive norm bound above and below unit mass, on the full closure. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

theorem det_bound {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)
    {D : ℝ} (hp : 0 < D) (h : ‖A‖ ≤ D) : ‖A.det‖ ≤ D^Fintype.card I := by
  have h₁ : ‖(D:ℂ)⁻¹ • A‖ ≤ 1 := by
    rw [norm_smul,norm_inv,Complex.norm_of_nonneg hp.le,inv_mul_le_iff₀ hp,mul_one]
    exact h
  have hh := Thermal.Su2Construction.contraction_det _ h₁
  rwa [Matrix.det_smul,norm_mul,norm_pow,norm_inv,Complex.norm_of_nonneg hp.le,
    inv_pow,inv_mul_le_iff₀ (pow_pos hp _),mul_one] at hh

variable [NeZero n] {β : ℝ} {U : Config (n*3)} {m : ℝ}

theorem massive_size (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) :
    ‖massive U m‖ ≤ max 1 m := by
  have he : massive U m = (((1+m)/2:ℝ):ℂ) • 1 +
      (((1-m)/2:ℝ):ℂ) • (chir * polarity (wilsonH U)) := by
    simp only [massive,overlap,Complex.ofReal_div,Complex.ofReal_ofNat,
      Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_sub]
    module
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,norm_one,mul_one,Complex.norm_of_nonneg (by positivity),
    Complex.norm_real,Real.norm_eq_abs,ActualU1MatrixSpectralU01.unitary_norm _
    (bg_unitary_factor β U (as_background h)),mul_one]
  rcases le_total m 1 with h₀ | h₀
  · rw [max_eq_left h₀,abs_of_nonneg (by linarith)]
    linarith
  rw [max_eq_right h₀,abs_of_nonpos (by linarith)]
  linarith

theorem lift_size (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) :
    ‖lifted U m‖ ≤ max 1 m + 1 := by
  rw [Fine.lifted]
  apply (norm_add_le _ _).trans
  apply add_le_add (massive_size h hm)
  apply (Matrix.l2_opNorm_mul _ _).trans
  rw [Matrix.l2_opNorm_conjTranspose,unit_average,one_mul]

end XuGap.Su2Construction.Scalar
end
