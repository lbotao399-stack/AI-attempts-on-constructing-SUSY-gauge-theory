import XuGap.SpinReality
import XuGap.ActualU1FiniteWellDefined

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Symplectic reality and the admitted finite sign
-/

open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU1PolaritySpectralU01

theorem chir_star {n : ℕ} : star (chir (n := n)) = chir := by
  unfold chir
  rw [liftSpin_star, grading_star]

theorem chir_sq {n : ℕ} : chir (n := n) * chir = 1 := by
  unfold chir
  rw [liftSpin_mul, grading_sq, liftSpin_one]

variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)

theorem fixed_wilson : (slotSwap n).fixed (wilsonH U) := by
  let J := slotSwap n
  refine J.fixed_prod (fixed_lift _ real_grading) ?_
  refine J.fixed_sum (J.fixed_neg J.fixed_one) (J.fixed_finset _ _ ?_)
  intro μ
  have h := fixed_shift U μ
  have c : conj (1/2:ℂ) = 1/2 := by simp [map_ofNat]
  exact J.fixed_sum (J.fixed_sub J.fixed_one (J.fixed_smul c (J.fixed_sum h (J.fixed_star h))))
    (J.fixed_prod (fixed_lift _ (real_gamma μ)) (J.fixed_smul c (J.fixed_sub h (J.fixed_star h))))

theorem fixed_polarity (ha : gaugeDensity β U ≠ 0) :
    (slotSwap n).fixed (polarity (wilsonH U)) := by
  let J := slotSwap n
  have h := fixed_wilson U
  refine J.fixed_prod (J.fixed_smul (by simp [map_ofNat]) h)
    (J.fixed_series _ (actual_series_summable β U ha) ?_)
  intro k
  exact J.fixed_smul (by simp [map_ofNat]) (J.fixed_pow
    (J.fixed_sub J.fixed_one (J.fixed_smul (by simp [map_ofNat]) (J.fixed_pow h 2))) k)

theorem polarity_star (ha : gaugeDensity β U ≠ 0) :
    star (polarity (wilsonH U)) = polarity (wilsonH U) := by
  rw [actual_polarity_is_spectral_sign β U ha]
  unfold spec
  rw [star_mul,star_mul,star_star,Matrix.star_eq_conjTranspose (Matrix.diagonal _),
    Matrix.diagonal_conjTranspose]
  have h (d : Slot n → ℝ) : star (fun i => (d i:ℂ)) = fun i => (d i:ℂ) := by
    funext i
    simp
  rw [h,mul_assoc]

theorem polarity_sq (ha : gaugeDensity β U ≠ 0) :
    polarity (wilsonH U) * polarity (wilsonH U) = 1 := by
  let V := (actual_wilson_hermitian U).eigenvectorUnitary
  let d := fun i => if 0 < (actual_wilson_hermitian U).eigenvalues i then (1:ℝ) else -1
  have hd : d*d = 1 := by ext i; simp [d]; split <;> simp
  rw [actual_polarity_is_spectral_sign β U ha, spec_mul V.val V.property.1 d d, hd,
    spec_one V.val V.property.2]

#print axioms XuGap.OriginalMeasure.chir_star
#print axioms XuGap.OriginalMeasure.chir_sq
#print axioms XuGap.OriginalMeasure.fixed_wilson
#print axioms XuGap.OriginalMeasure.fixed_polarity
#print axioms XuGap.OriginalMeasure.polarity_star
#print axioms XuGap.OriginalMeasure.polarity_sq

end XuGap.OriginalMeasure
