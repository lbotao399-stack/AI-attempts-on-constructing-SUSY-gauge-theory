import XuGap.OriginalU05FluxFarIntegral851
open MeasureTheory
namespace XuGap.NativeSchwartz
theorem originalU05ActualFluxSign851 (m ε C D E : ℝ)
    (he : 0 ≤ ε) (he' : ε < 2/5)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (f h : ℝ → ℝ → ℝ) (A : ℝ → ℝ)
    (hf : ∀ R ≥ 1, Continuous (f R)) (hh : ∀ R ≥ 1, Continuous (h R))
    (hfar : ∀ R ≥ 1, ∀ x : ℝ, 0 < x → x ≤ 1 →
      f R x ≤ C * R^(-2:ℝ) * x^(-3-ε:ℝ))
    (htaylor : ∀ R ≥ 1, ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ x : ℝ, 0 ≤ x → x ≤ s →
      f R x ≤ f R s + D*R^(2:ℝ)*s^2)
    (hneg : ∀ R ≥ 1, ∀ x ≥ 1, x ≤ 2 → h R x ≤ 0)
    (hpos : ∀ R ≥ 1, 0 ≤ A R)
    (hbalance : ∀ R ≥ 1,
      2*A R ≤ -2*m + 2*(∫ x in (0:ℝ)..1, f R x) + 2*(∫ x in (1:ℝ)..2, h R x)
        + E*R^(-2:ℝ)) :
    m ≤ 0 := by
  apply originalU05FluxSignLimit851 m (4*C+2*D+E) ε he'
  intro R hR
  let s := R^(-(4/5:ℝ))
  obtain ⟨hs,hs1,h1,h2⟩ := originalU05FluxSignRate851 R ε hR he
  have hsmall := originalU05FluxFarIntegral851 (f R) R ε C D s hR he hC hs hs1 (hf R hR) (hfar R hR) (htaylor R hR s hs hs1)
  have hbig : (∫ x in (1:ℝ)..2, h R x) ≤ 0 := by
    have hh' := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (1:ℝ)≤2)
      ((hh R hR).intervalIntegrable 1 2) (intervalIntegrable_const (c := (0:ℝ)))
      (fun x hx => hneg R hR x hx.1 hx.2)
    simpa using hh'
  have hsmall' : (∫ x in (0:ℝ)..1, f R x) ≤
      (2*C+D)*R^(-(2/5:ℝ)+ε) := by
    calc
      _ ≤ 2*C*(R^(-2:ℝ)*s^(-2-ε:ℝ))+D*(R^(2:ℝ)*s^3) := by
        convert hsmall using 1; ring
      _ ≤ 2*C*R^(-(2/5:ℝ)+ε)+D*R^(-(2/5:ℝ)+ε) := by
        have hs3 : s^3 = s^(3:ℝ) := (Real.rpow_natCast s 3).symm
        rw [hs3]
        exact add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith)) (mul_le_mul_of_nonneg_left h2 hD)
      _ = _ := by ring
  have hE' := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR (show (-2:ℝ) ≤ -(2/5:ℝ)+ε by linarith)) hE
  have hB := hbalance R hR
  have hA := hpos R hR
  nlinarith
#print axioms originalU05ActualFluxSign851
end XuGap.NativeSchwartz
