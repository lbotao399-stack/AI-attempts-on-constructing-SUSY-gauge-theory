import Su2Fine.Wilson
import Su2Construction.CenterPositive

/-! Subtract four times the spectral sign before multiplying by chirality. This transfers the Wilson estimate without interchanging the modulus and the overlap matrix. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01 ActualU1WilsonGapAlgebraU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable [NeZero n] {β : ℝ} {U : Config n}

theorem shifted_sign (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) :
    ‖wilsonH U - (4:ℂ) • polarity (wilsonH U)‖ ≤ 3293/1000 := by
  let a := (actual_wilson_hermitian U).eigenvalues
  let V : Op n := (actual_wilson_hermitian U).eigenvectorUnitary.val
  let d : Slot n → ℝ := fun i => if 0 < a i then 1 else -1
  have hp : polarity (wilsonH U) = spec V d := bg_sign β U (as_background h)
  have hs : wilsonH U = spec V a := (actual_wilson_hermitian U).spectral_theorem
  have he : wilsonH U - (4:ℂ) • polarity (wilsonH U) = spec V (a - (4:ℝ) • d) := by
    rw [hp,spec_sub,spec_smul,Complex.ofReal_ofNat,hs]
  have hv : ‖V‖ = 1 := ActualU1MatrixSpectralU01.unitary_norm _
    (actual_wilson_hermitian U).eigenvectorUnitary.property.1
  have hb (i : Slot n) : ‖((a i - 4 * d i:ℝ):ℂ)‖ ≤ 3293/1000 := by
    have hi : 707/1000 ≤ |a i| ∧ |a i| ≤ 7293/1000 := wilson_interval h i
    rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
    dsimp only [d]
    split
    next hi' => rw [abs_of_pos hi'] at hi; constructor <;> linarith
    next hi' => rw [abs_of_nonpos (le_of_not_gt hi')] at hi; constructor <;> linarith
  rw [he,spec]
  apply (norm_mul_le _ _).trans
  rw [norm_star,hv,mul_one]
  apply (norm_mul_le _ _).trans
  rw [hv,one_mul]
  exact ActualU1MatrixSpectralU01.diagonal_norm_le _ _ (by norm_num) hb

theorem shifted_overlap (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) :
    ‖(actualWilsonFrame U).H0 + (4:ℂ) • (1:Op n) - (8:ℂ) • overlap U‖ ≤ 3293/1000 := by
  let W := actualWilsonFrame U
  have hc : star (chir:Op n) * chir = 1 := W.chirSA ▸ W.chirSq
  have he : chir * wilsonH U = (actualWilsonFrame U).H0 := by
    rw [← actual_H_literal U,WilsonFrame.H,← mul_assoc]
    change W.chir * W.chir * W.H0 = W.H0
    rw [W.chirSq,one_mul]
  have hm : (actualWilsonFrame U).H0 + (4:ℂ) • (1:Op n) - (8:ℂ) • overlap U =
      chir * (wilsonH U - (4:ℂ) • polarity (wilsonH U)) := by
    rw [overlap,mul_sub,he,mul_smul_comm]
    module
  rw [hm,unitary_mul _ _ hc]
  exact shifted_sign h

end XuGap.Su2Construction.Fine
end
