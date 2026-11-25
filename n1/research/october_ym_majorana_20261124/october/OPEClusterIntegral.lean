-- SPDX-License-Identifier: Apache-2.0
import OPESpec
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false
noncomputable section
namespace YMReview.OPE
open YangMills YangMills.Hierarchy MeasureTheory Set
open scoped BigOperators

/-- Radial Lebesgue integration of a measurable complex residual dominated on
    the punctured interval by the stated real power. -/
private theorem radial_integral {R p : ℝ} (hR : 0 < R) (hp : 0 < p)
    {f : ℝ → ℂ} (hm : AEStronglyMeasurable f (volume.restrict (Ioo 0 R)))
    (h : ∀ r ∈ Ioo 0 R, ‖f r‖ ≤ r ^ (p - 1)) :
    IntegrableOn f (Ioo 0 R) ∧ (∫ r in Ioo 0 R, ‖f r‖) ≤ R ^ p / p := by
  have hpow : IntegrableOn (fun r : ℝ => r ^ (p - 1)) (Ioo 0 R) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hR).2 (by linarith)
  have hb : ∀ᵐ r ∂volume.restrict (Ioo 0 R), ‖f r‖ ≤ r ^ (p - 1) :=
    (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall h)
  refine ⟨hpow.mono' hm hb, ?_⟩
  calc
    (∫ r in Ioo 0 R, ‖f r‖) ≤ ∫ r in Ioo 0 R, r ^ (p - 1) :=
      integral_mono_ae (hpow.mono' hm hb).norm hpow hb
    _ = R ^ p / p := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
          integral_rpow (Or.inl (show -1 < p - 1 by linarith))]
      simp [Real.zero_rpow hp.ne']

/-- With one of the n+1 field positions taken as the center there are 4n
    relative coordinates. The radius below is uniform in every phase and all
    separated shapes, even when these vary measurably with the radius. -/
theorem cluster_radial_remainder {g : GaugeGroup} {C : WilsonFamily g}
    {T : Hierarchy C} (h : CommonOPE T) {n m : ℕ}
    (a : Fin (n + 1) → T.Tag) (b : Fin m → T.Tag) (D : ℕ)
    (M η c ε p : ℝ) (hM : 0 ≤ M) (hη : 0 < η) (hc : 0 < c) (hε : 0 < ε)
    (he : p = 4 * (n : ℝ) + D + 1 - (∑ i, ((a i).1 : ℝ)) - ε) (hp : 0 < p) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ R : ℝ, 0 < R → R ≤ ρ →
      ∀ (s : ℝ → Option T.Character) (x : ℝ → Fin (n + 1) → Spacetime)
        (o : ℝ → Spacetime) (y : ℝ → Fin m → Spacetime),
        (∀ r ∈ Ioo 0 R, Cluster r M η (x r) (o r) ∧ Spectators c (y r) (o r)) →
        let f := fun r : ℝ => (r ^ (4 * (n : ℝ) - 1) : ℝ) •
          (T.grouped (s r) a (x r) b (y r) - truncated T (s r) a (x r) b (y r) (o r) D)
        AEStronglyMeasurable f (volume.restrict (Ioo 0 R)) →
        IntegrableOn f (Ioo 0 R) ∧ (∫ r in Ioo 0 R, ‖f r‖) ≤ R ^ p / p := by
  obtain ⟨ρ, hρ, bound⟩ := h.remainder_radius a b D M η c ε hM hη hc hε
  refine ⟨ρ, hρ, ?_⟩
  intro R hR hsmall s x o y hxy f hm
  apply radial_integral hR hp hm
  intro r hr
  obtain ⟨hx, hy⟩ := hxy r hr
  have hb := bound r hr.1 (hr.2.trans_le hsmall) (s r) (x r) (o r) (y r) hx hy
  change ‖(r ^ (4 * (n : ℝ) - 1) : ℝ) • _‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hr.1.le _)]
  refine (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hr.1.le _)).trans_eq ?_
  rw [← Real.rpow_add hr.1, he]
  congr 1
  ring

end YMReview.OPE

#print axioms YMReview.OPE.cluster_radial_remainder
