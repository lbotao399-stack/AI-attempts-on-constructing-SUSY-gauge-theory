import XuGap.WardTaperExchange

/-!
# Total variation against gauge resampling from the two actual marginals
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied XuGap.ActualU1SourceWellDefinedU01
open XuGap.WardImbalance
open MeasureTheory XuGap.ActualU1GaugeContinuityU01 XuGap.ActualU1AdmittedPolarityU01
namespace XuGap.WardTaper

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p q r K F : X → ℝ}

theorem exchange_integral (hi : Integrable p μ) (hj : Integrable q μ) (hr : Integrable r μ)
    (hc : Integrable (fun x => K x * p x) μ)
    (ht : Integrable (fun x => (p x-q x)*F x) μ)
    (hm : ∫ x, p x ∂μ = ∫ x, q x ∂μ)
    (hs : ∀ᵐ x ∂μ, 0 ≤ p x ∧ q x ≤ r x ∧ 0 ≤ K x ∧ p x ≤ Real.exp (K x) * r x ∧
        0 ≤ F x ∧ F x ≤ 1) :
    |∫ x, (p x-q x)*F x ∂μ| ≤ (∫ x, K x*p x ∂μ) + ((∫ x, r x ∂μ)-(∫ x, p x ∂μ)) := by
  have hb (G : X → ℝ) (hg : Integrable (fun x => (p x-q x)*G x) μ)
      (hg' : ∀ᵐ x ∂μ, 0 ≤ G x ∧ G x ≤ 1) :
      ∫ x, (p x-q x)*G x ∂μ ≤ (∫ x, K x*p x ∂μ) + ((∫ x, r x ∂μ)-(∫ x, p x ∂μ)) := by
    have h : ∀ᵐ x ∂μ, (p x-q x)*G x ≤ K x*p x + (r x-q x) := by
      filter_upwards [hs,hg'] with x hx hG
      obtain ⟨hp,hq,hk,he,_⟩ := hx
      exact exchange_scalar hp hq hk he hG.1 hG.2
    have hx := integral_mono_ae hg (hc.add (hr.sub hj)) h
    have hd : Integrable (fun x => r x-q x) μ := hr.sub hj
    change (∫ x, (p x-q x)*G x ∂μ) ≤ ∫ x, K x*p x + (r x-q x) ∂μ at hx
    rw [integral_add hc hd,integral_sub hr hj,← hm] at hx
    exact hx
  refine abs_le.mpr ⟨?_,hb F ht (hs.mono fun _ h => h.2.2.2.2)⟩
  have hd : Integrable (fun x => (p x-q x)*(1-F x)) μ := by
    simp only [mul_sub, mul_one]
    exact (hi.sub hj).sub ht
  have hh := hb _ hd (hs.mono fun _ h => ⟨sub_nonneg.mpr h.2.2.2.2.2,sub_le_self _ h.2.2.2.2.1⟩)
  have hq : Integrable (fun x => p x-q x) μ := hi.sub hj
  simp only [mul_sub,mul_one] at hh
  rw [integral_sub hq ht,integral_sub hi hj,← hm,sub_self,zero_sub] at hh
  exact neg_le.mp hh

variable {n : ℕ} [NeZero n] {β : ℝ} {a h : Slot n → ℝ} {U V : X → Config n}

theorem resample_test (a0 : ∀ i, 0 ≤ a i) (a1 : ∀ i, a i < 1) (hh : ∀ i, 0 < h i)
    (hi : Integrable (fun x => native a (U x)) μ)
    (hj : Integrable (fun x => native a (V x)) μ)
    (hr : Integrable (fun x => native (advance a h) (V x)) μ)
    (hc : Integrable (fun x => K x * native a (U x)) μ)
    (ht : Integrable (fun x => (native a (U x)-native a (V x))*F x) μ)
    (hl : ∫ x, native a (U x) ∂μ = total β a)
    (hm : ∫ x, native a (V x) ∂μ = total β a)
    (hn : ∫ x, native (advance a h) (V x) ∂μ = total β (advance a h))
    (hv : ∀ᵐ x ∂μ, gaugeDensity β (V x) ≠ 0 ∧ 0 ≤ K x ∧
      expense (relative a h (overlap (U x)-overlap (V x))) (diag h) / 4 ≤ K x ∧
      0 ≤ F x ∧ F x ≤ 1) :
    |∫ x, (native a (U x)-native a (V x))*F x ∂μ| ≤
      (∫ x, K x*native a (U x) ∂μ) + (total β (advance a h)-total β a) := by
  rw [← hn,← hl]
  refine exchange_integral hi hj hr hc ht (hl.trans hm.symm) ?_
  filter_upwards [hv] with x hx
  obtain ⟨hp,hk,he,hf⟩ := hx
  exact ⟨amplitude_nn _ _,advance_mono hp a0 a1 hh,hk,
    (native_signed hp a0 a1 hh).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (amplitude_nn _ _)),hf⟩

#print axioms XuGap.WardTaper.exchange_integral
#print axioms XuGap.WardTaper.resample_test

end XuGap.WardTaper
