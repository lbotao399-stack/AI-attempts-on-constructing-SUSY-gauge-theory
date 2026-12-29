import XuGap.OriginalU05FluxSignRate851
import Mathlib.Analysis.SpecialFunctions.Integrals
open MeasureTheory Set
namespace XuGap.NativeSchwartz
theorem originalU05FluxPowerIntegral851 (s ε : ℝ) (hs : 0 < s)
    (hs1 : s ≤ 1) (he : 0 ≤ ε) :
    (∫ x in s..1, x ^ (-3-ε:ℝ)) ≤ s^(-2-ε:ℝ) := by
  have hz : (0:ℝ) ∉ uIcc s 1 := by
    rw [uIcc_of_le hs1]
    exact fun hz => not_le_of_gt hs hz.1
  rw [integral_rpow (Or.inr ⟨by linarith,hz⟩)]
  have hd : 0 < 2+ε := by linarith
  have hp : 0 ≤ s^(-2-ε:ℝ) := Real.rpow_nonneg hs.le _
  rw [show (-3-ε:ℝ)+1 = -2-ε by ring,Real.one_rpow]
  have hh : (1-s^(-2-ε:ℝ))/(-2-ε) = (s^(-2-ε:ℝ)-1)/(2+ε) := by
    rw [show (-2-ε:ℝ) = -(2+ε) by ring,div_neg]
    ring
  rw [hh]
  exact (div_le_iff₀ hd).2 (by nlinarith [mul_nonneg hp he])
theorem originalU05FluxFarIntegral851 (f : ℝ → ℝ) (R ε C D s : ℝ)
    (hR : 1 ≤ R) (he : 0 ≤ ε) (hC : 0 ≤ C)
    (hs : 0 < s) (hs1 : s ≤ 1) (hf : Continuous f)
    (hfar : ∀ x : ℝ, 0 < x → x ≤ 1 → f x ≤ C * R^(-2:ℝ) * x^(-3-ε:ℝ))
    (hsmooth : ∀ x : ℝ, 0 ≤ x → x ≤ s →
      f x ≤ f s + D*R^(2:ℝ)*s^2) :
    (∫ x in (0:ℝ)..1, f x) ≤ 2*C*R^(-2:ℝ)*s^(-2-ε:ℝ)+D*R^(2:ℝ)*s^3 := by
  let B := C*R^(-2:ℝ)*s^(-3-ε:ℝ)+D*R^(2:ℝ)*s^2
  have hB : ∀ x ∈ Icc (0:ℝ) s, f x ≤ B := fun x hx =>
    (hsmooth x hx.1 hx.2).trans (add_le_add_right (hfar s hs hs1) _)
  have hsmall := intervalIntegral.integral_mono_on (μ := volume) hs.le (hf.intervalIntegrable _ _)
    (intervalIntegrable_const (c:=B)) hB
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hsmall
  have hpow : ContinuousOn (fun x : ℝ => x^(-3-ε:ℝ)) (uIcc s 1) := by
    rw [uIcc_of_le hs1]
    exact continuousOn_id.rpow_const (fun x hx => Or.inl <| ne_of_gt <| hs.trans_le hx.1)
  have hpowint := hpow.intervalIntegrable (μ := volume)
  have hfarint := intervalIntegral.integral_mono_on (μ := volume) hs1 (hf.intervalIntegrable _ _)
    (hpowint.const_mul (C*R^(-2:ℝ))) (fun x hx => hfar x (hs.trans_le hx.1) hx.2)
  rw [intervalIntegral.integral_const_mul] at hfarint
  have hRp : 0 < R := by linarith
  have hn : 0 ≤ C * R^(-2:ℝ) := mul_nonneg hC (Real.rpow_nonneg hRp.le _)
  have hbig := hfarint.trans (mul_le_mul_of_nonneg_left (originalU05FluxPowerIntegral851 s ε hs hs1 he) hn)
  have hsf : s * s^(-3-ε:ℝ) = s^(-2-ε:ℝ) := by
    calc
      s*s^(-3-ε:ℝ) = s^(1:ℝ)*s^(-3-ε:ℝ) := by rw [Real.rpow_one]
      _ = s^(-2-ε:ℝ) := by rw [←Real.rpow_add hs]; congr 1; ring
  rw [←intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 s) (hf.intervalIntegrable s 1)]
  calc
    (∫ x in (0:ℝ)..s, f x)+(∫ x in s..1, f x) ≤
      s*B + C*R^(-2:ℝ)*s^(-2-ε:ℝ) := add_le_add hsmall hbig
    _ = _ := by
      dsimp [B]
      rw [mul_add]
      have h₁ : s*(C*R^(-2:ℝ)*s^(-3-ε:ℝ)) = C*R^(-2:ℝ)*s^(-2-ε:ℝ) := by
        rw [←hsf]; ring
      rw [h₁]
      ring
#print axioms originalU05FluxPowerIntegral851
#print axioms originalU05FluxFarIntegral851
end XuGap.NativeSchwartz
