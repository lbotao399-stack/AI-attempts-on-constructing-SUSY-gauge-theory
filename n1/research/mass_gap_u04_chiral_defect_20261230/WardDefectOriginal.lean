import XuGap.WardDefectEnvelope
import XuGap.WardDefectArray
import XuGap.WardContactIntegral

/-!
# Centered words under the original measure

Only one fixed truncation is used for every array obeying the bounds.
-/

noncomputable section
open MeasureTheory XuGap.OriginalMeasure
open XuGap.WardGram XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFilledCenteredNative948
namespace XuGap.WardDefect

variable {n k : ℕ} [NeZero n] (β m : ℝ) (p q : ℕ) {b : ℝ}

theorem numerator (e : Even n) (hm : 0 ≤ m) (hm₁ : m ≤ 1) (hp : 0 < p)
    (hb : 0 < b) (hmb : m ≤ b) (f : Config n → Fin k → NativeRow n) (hf : Continuous f)
    {d : ℕ} (hd : ∀ U, gaugeDensity β U ≠ 0 → d ≤ defect U m (f U)) (hq : k+d ≤ q)
    {L : ℝ} (hl : ∀ U, gaugeDensity β U ≠ 0 → Real.sqrt (m^d * price m (f U) / b^(k+d)) ≤ L) :
    Integrable (fun U => (gaugeDensity β U:ℂ) *
      LatticeGap.berezin U m (centered (List.ofFn (f U)))) (linkMeasure n) ∧
    ‖∫ U, (gaugeDensity β U:ℂ) *
      LatticeGap.berezin U m (centered (List.ofFn (f U))) ∂linkMeasure n‖ ≤
        L * mass β m p q b n := by
  refine ⟨WardContact.centered_integrable β m f hf,?_⟩
  rw [mass,← integral_const_mul]
  apply norm_integral_le_of_norm_le ((envelope_integrable _ _ _ _ _ hp).const_mul _)
  refine Filter.Eventually.of_forall ?_
  intro U
  by_cases ha : gaugeDensity β U = 0
  · simp [envelope,ha]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (density_nonneg _ _),
    envelope,mul_left_comm L]
  apply mul_le_mul_of_nonneg_left _ (density_nonneg _ _)
  exact (array β U m (f U) p q e ha hm hm₁ hp hb hmb (hd U ha) hq).trans
    (mul_le_mul_of_nonneg_right (hl U ha) (reference_nn _ _ _ _))

theorem original (e : Even n) (hm : 0 ≤ m) (hm₁ : m ≤ 1) (hp : 0 < p)
    (hb : 0 < b) (hmb : m ≤ b) (f : Config n → Fin k → NativeRow n) (hf : Continuous f)
    {d : ℕ} (hd : ∀ U, gaugeDensity β U ≠ 0 → d ≤ defect U m (f U)) (hq : k+d ≤ q)
    {L : ℝ} (hl : ∀ U, gaugeDensity β U ≠ 0 → Real.sqrt (m^d * price m (f U) / b^(k+d)) ≤ L)
    (hz : 0 < mass β m p 0 b n) :
    ‖LatticeGap.expect β m (fun U => centered (List.ofFn (f U)))‖ ≤
      L * mass β m p q b n / mass β m p 0 b n := by
  have he : (mass β m p 0 b n:ℂ) = denominator (n := n) β m := by
    rw [mass_zero β m p b hp,same_vacuum β m p e hm hp]
  rw [LatticeGap.expect,norm_div,← he,Complex.norm_of_nonneg hz.le]
  exact div_le_div_of_nonneg_right (numerator β m p q e hm hm₁ hp hb hmb f hf hd hq hl).2 hz.le

#print axioms XuGap.WardDefect.numerator
#print axioms XuGap.WardDefect.original

end XuGap.WardDefect
