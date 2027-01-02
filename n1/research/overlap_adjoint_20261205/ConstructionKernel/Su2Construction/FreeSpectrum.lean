import Su2Construction.Tail
import XuGap.FreeOverlap

/-! The free Wilson modulus has all eigenvalues in [1,7] on the given
four-seam torus. The lower endpoint uses the full positive cross Gram sum. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open ActualU1PolarityConvergenceU01 ActualU1PolaritySpectralU01

open scoped ComplexOrder
open ActualU1WilsonGapAlgebraU01 ActualU1WilsonFrameU01

variable {n : ℕ} [NeZero n]

theorem free_square :
    ((wilsonH (1:Config n))^2 - 1).PosSemidef ∧ ‖wilsonH (1:Config n)‖ ≤ 7 := by
  let W := actualWilsonFrame (1:Config n)
  have hc := W.H_square_error (e := 0) (fun i j _ =>
    Switch.fromCommute (flat_commute i j))
  rw [mul_zero,norm_le_zero_iff,sub_eq_zero] at hc
  change (W.H^2 - 1).PosSemidef ∧ ‖W.H‖ ≤ 7
  rw [hc]
  refine ⟨W.gramSum_psd,?_⟩
  have hs : ‖W.H‖ * ‖W.H‖ = ‖W.H^2‖ := by
    rw [← CStarRing.norm_star_mul_self, W.H_star,pow_two]
  have hn : ‖W.H^2‖ ≤ 49 := by
    rw [sub_eq_iff_eq_add.mp hc]
    apply (norm_add_le _ _).trans
    rw [norm_one]
    linarith [W.gramSum_norm]
  nlinarith

theorem spec_positive {I : Type} [Fintype I] [DecidableEq I]
    (V : Matrix I I ℂ) (hv : star V * V = 1) (x : I → ℝ) :
    (spec V x).PosSemidef ↔ ∀ i, 0 ≤ x i := by
  constructor
  · intro h i
    have hh : (star V * (V * Matrix.diagonal (fun i => (x i:ℂ)) * star V) * V).PosSemidef :=
      h.conjTranspose_mul_mul_same V
    rw [← mul_assoc,← mul_assoc,hv,one_mul,mul_assoc,hv,mul_one] at hh
    exact Complex.zero_le_real.mp (Matrix.posSemidef_diagonal_iff.mp hh i)
  · intro h
    have hh := Matrix.posSemidef_diagonal_iff.mpr
      (show ∀ i, 0 ≤ (x i:ℂ) from fun i => Complex.zero_le_real.mpr (h i))
    exact hh.mul_mul_conjTranspose_same V

theorem free_modulus :
    let H := wilsonH (1:Config n)
    let R := H * polarity H
    (R - 1).PosSemidef ∧ ((7:ℂ) • (1:Op n) - R).PosSemidef := by
  let H := wilsonH (1:Config n)
  let hH := actual_wilson_hermitian (1:Config n)
  let V := hH.eigenvectorUnitary.val
  let x := hH.eigenvalues
  have hv : star V * V = 1 := hH.eigenvectorUnitary.property.1
  have hv' : V * star V = 1 := hH.eigenvectorUnitary.property.2
  have hs : H = spec V x := hH.spectral_theorem
  have hsq : (H^2 - 1).PosSemidef := free_square.1
  rw [pow_two,hs,spec_mul _ hv,← spec_one _ hv',← spec_sub,spec_positive _ hv] at hsq
  have hx (i : Slot n) : 1 ≤ |x i| ∧ |x i| ≤ 7 := by
    have h₀ : 0 ≤ x i * x i - 1 := hsq i
    exact ⟨by nlinarith [sq_abs (x i), abs_nonneg (x i)],
      (eigen_abs_le_norm H hH i).trans free_square.2⟩
  have hh : gaugeDensity 0 (1:Config n) ≠ 0 :=
    (ActualU2GaugeMass.identity_gauge_positive 0).ne'
  have he : H * polarity H = spec V (fun i => |x i|) := by
    have hp : polarity H = spec V (fun i => if 0 < x i then 1 else -1) :=
      actual_polarity_is_spectral_sign _ _ hh
    rw [hp,hs,spec_mul _ hv]
    apply congrArg (spec V)
    funext i
    change x i * (if 0 < x i then 1 else -1) = |x i|
    split
    · rename_i h; rw [mul_one,abs_of_pos h]
    · rename_i h; rw [mul_neg_one,abs_of_nonpos (not_lt.mp h)]
  change (H * polarity H - 1).PosSemidef ∧
    ((7:ℂ) • (1:Op n) - H * polarity H).PosSemidef
  rw [he,← spec_one _ hv',← spec_sub,spec_positive _ hv]
  constructor
  · exact fun i => sub_nonneg.mpr (hx i).1
  · have e : (7:ℂ) = ((7:ℝ):ℂ) := by norm_num
    rw [e,← spec_smul,← spec_sub,spec_positive _ hv]
    intro i
    simpa only [Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one] using
      sub_nonneg.mpr (hx i).2

end XuGap.Su2Construction
end
