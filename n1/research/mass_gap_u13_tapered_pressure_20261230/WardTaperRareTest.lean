import XuGap.WardTaperRarity

/-!
# Transfer of every measured event at its exponential rate
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied XuGap.ActualU1SourceWellDefinedU01
open XuGap.WardImbalance
open MeasureTheory XuGap.ActualU1GaugeContinuityU01 XuGap.ActualU1AdmittedPolarityU01
namespace XuGap.WardTaper

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p q K : X → ℝ}
  {S : Set X} {r z D B : ℝ}

theorem rarity_integral (hr : 0 ≤ r)
    (hi : Integrable p μ) (hj : Integrable q μ)
    (hk : Integrable (fun x => Real.exp (r*K x)*p x) μ)
    (hc : ∀ᵐ x ∂μ, 0 ≤ p x ∧ p x ≤ Real.exp (K x)*q x)
    (hu : ∫ x in S, q x ∂μ ≤ Real.exp (-D)*z)
    (hv : ∫ x, Real.exp (r*K x)*p x ∂μ ≤ Real.exp B*z) :
    ∫ x in S, p x ∂μ ≤ Real.exp ((B-r*D)/(r+1))*z := by
  refine optimize_rarity hr hu hv (fun l => ?_)
  have hh : ∀ᵐ x ∂μ.restrict S, (r+1)*p x ≤ r*Real.exp l*q x +
      Real.exp (-(r*l)) * (Real.exp (r*K x)*p x) :=
    (ae_restrict_of_ae hc).mono fun _ h => rarity_scalar l hr h.1 h.2
  have ha := hj.integrableOn (s := S) |>.const_mul (r*Real.exp l)
  have hb := hk.integrableOn (s := S) |>.const_mul (Real.exp (-(r*l)))
  have hx := integral_mono_ae (hi.integrableOn.const_mul (r+1)) (ha.add hb) hh
  change ∫ x in S, (r+1)*p x ∂μ ≤ ∫ x in S, r*Real.exp l*q x +
      Real.exp (-(r*l)) * (Real.exp (r*K x)*p x) ∂μ at hx
  rw [integral_add ha hb,integral_const_mul,integral_const_mul,integral_const_mul] at hx
  exact hx.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (setIntegral_le_integral hk
    (hc.mono fun _ h => mul_nonneg (Real.exp_pos _).le h.1)) (Real.exp_pos _).le))

variable {n : ℕ} [NeZero n] {β : ℝ} {a h : Slot n → ℝ} {U V : X → Config n}

theorem rarity_native (hr : 0 ≤ r)
    (a0 : ∀ i, 0 ≤ a i) (a1 : ∀ i, a i < 1) (hh : ∀ i, 0 < h i)
    (hi : Integrable (fun x => native a (U x)) μ)
    (hj : Integrable (fun x => native (advance a h) (V x)) μ)
    (hk : Integrable (fun x => Real.exp (r*K x)*native a (U x)) μ)
    (hc : ∀ᵐ x ∂μ, gaugeDensity β (V x) ≠ 0 ∧
      expense (relative a h (overlap (U x)-overlap (V x))) (diag h) / 4 ≤ K x)
    (hu : ∫ x in S, native (advance a h) (V x) ∂μ ≤ Real.exp (-D)*total β (advance a h))
    (hv : ∫ x, Real.exp (r*K x)*native a (U x) ∂μ ≤ Real.exp B * total β (advance a h)) :
    ∫ x in S, native a (U x) ∂μ ≤ Real.exp ((B-r*D)/(r+1))*total β (advance a h) := by
  refine rarity_integral hr hi hj hk ?_ hu hv
  filter_upwards [hc] with x hx
  exact ⟨amplitude_nn _ _, (native_signed hx.1 a0 a1 hh).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx.2) (amplitude_nn _ _))⟩

#print axioms XuGap.WardTaper.rarity_integral
#print axioms XuGap.WardTaper.rarity_native

end XuGap.WardTaper
