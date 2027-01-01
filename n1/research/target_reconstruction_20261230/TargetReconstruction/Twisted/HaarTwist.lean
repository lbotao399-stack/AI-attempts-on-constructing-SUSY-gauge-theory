import TargetReconstruction.Auxiliary.Haar
import TargetReconstruction.Twisted.Corner

/-! The signed Haar comparison by doubling each sample and translating the shared boundary. -/

namespace TargetReconstruction.Step05
open Paper MeasureTheory AuxBoundary Filter
open scoped ComplexOrder
noncomputable section

namespace Haar

variable {N : ℕ+}

/-- Averaging the integrand with a left translate preserves its sign after integration. -/
private lemma translate_nonneg {F : GaugeField (N*2) → ℂ} (hm : Measurable F)
    (C : ℝ) (hC : ∀ U, ‖F U‖ ≤ C) (g : GaugeField (N*2))
    (hs : ∀ (G : BField N 3) (k : ℕ) (ξ : Fin k → PField N 3),
      0 ≤ ∑ i, ∑ j,
        let U := merge G (ξ i) (reflectHalf N 3 (ξ j))
        F U + F (g * U)) :
    0 ≤ (∫ U, F U ∂gaugeMeasure (N*2)).re := by
  let S := fun U => F U + F (g * U)
  have ht := hm.comp (measurable_const_mul g)
  have hS : Measurable S := hm.add ht
  have hB (U) : ‖S U‖ ≤ C + C := (norm_add_le _ _).trans (add_le_add (hC _) (hC _))
  have hi : Integrable S (gaugeMeasure (N*2)) :=
    Integrable.of_bound hS.aestronglyMeasurable _ (Eventually.of_forall hB)
  have hp : 0 ≤ ∫ U, S U ∂gaugeMeasure (N*2) := by
    rw [integral_boundarySplit 3 S hi]
    apply integral_nonneg
    intro G
    have he (x : PField N 3) :
        (∫ y, S (merge G x y) ∂mHaar N 3) =
          ∫ y, S (merge G x (reflectHalf N 3 y)) ∂pHaar N 3 :=
      ((reflectHalf_preserving N 3).integral_comp' (fun y => S (merge G x y))).symm
    simp_rw [he]
    let U : PField N 3 × PField N 3 → GaugeField (N*2) :=
      fun z => merge G z.1 (reflectHalf N 3 z.2)
    have hU : Measurable U :=
      (boundarySplit N 3).symm.measurable.comp (measurable_const.prodMk
        (measurable_fst.prodMk ((reflectHalf N 3).measurable.comp measurable_snd)))
    exact integral_kernel (pHaar N 3) (S ∘ U) (hS.comp hU) _ (fun z => hB (U z)) (hs G)
  letI : Measure.IsMulLeftInvariant (gaugeMeasure (N*2)) := by
    unfold gaugeMeasure
    infer_instance
  have hf : Integrable F (gaugeMeasure (N*2)) :=
    Integrable.of_bound hm.aestronglyMeasurable C (Eventually.of_forall hC)
  have hg : Integrable (fun U => F (g * U)) (gaugeMeasure (N*2)) :=
    Integrable.of_bound ht.aestronglyMeasurable C (Eventually.of_forall fun U => hC _)
  unfold S at hp
  rw [integral_add hf hg, integral_mul_left_eq_self] at hp
  have hr := (Complex.nonneg_iff.mp hp).1
  rw [Complex.add_re] at hr
  linarith

private lemma doubled_sum {k : ℕ} (K : Fin k × Bool → Fin k × Bool → ℂ)
    (e : Fin (Fintype.card (Fin k × Bool)) ≃ Fin k × Bool) :
    (∑ i, ∑ j, K (e i) (e j)) = ∑ i, ∑ j, ∑ s, ∑ t, K (i,s) (j,t) := by
  simp_rw [e.sum_comp (K _)]
  rw [e.sum_comp (fun a => ∑ b, K a b)]
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma box_bound (b : Bool) (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c)
    {f : GaugeField (N*2) → ℂ} (hf : Measurable f) (hb : ∃ C, ∀ U, ‖f U‖ ≤ C) :
    Measurable (fun U => (boxWeight b β c U : ℂ) * f U) ∧
      ∃ C, ∀ U, ‖(boxWeight b β c U : ℂ) * f U‖ ≤ C := by
  cases b
  · exact weighted_bound β hc hf hb
  have hflip : Continuous (flipLinks (N:=N*2)) := by
    rw [show flipLinks (N:=N*2) = (fun U => flipLinks 1 * U) from (funext flip_mul).symm]
    exact continuous_const.mul continuous_id
  have hw : Continuous (fun U : GaugeField (N*2) => (boxWeight true β c U : ℂ)) := by
    simp only [boxWeight, if_true, corner_factor]
    exact Complex.continuous_ofReal.comp
      (((slabWeight_continuous 3 .boundary β hc).mul
        ((slabWeight_continuous 3 .plus β hc).comp hflip)).mul
        (slabWeight_continuous 3 .minus β hc))
  obtain ⟨C, hC⟩ := hb
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  refine ⟨hw.measurable.mul hf, B * C, fun U => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hB U (Set.mem_univ U)) (hC U) (norm_nonneg _)
    ((norm_nonneg _).trans (hB U (Set.mem_univ U)))

private def combined (b : Bool) (β : ℝ) (c : SU2 → ℝ)
    (f : Bool → GaugeField (N*2) → ℂ) (r : ℝ) (U : GaugeField (N*2)) : ℂ :=
  (wilsonWeight β c U : ℂ) * f true U + r * ((boxWeight b β c U : ℂ) * f false U)

private def coeff (b : Bool) (β : ℝ) (c : SU2 → ℝ) (r : ℝ)
    (G : BField N 3) (x : PField N 3) (s : Bool) : ℝ :=
  if s then Wplus β c G x else r * Wplus β c (if b then flipBoundary G else G) x

private lemma combined_merge (b : Bool) (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c)
    (f : Bool → GaugeField (N*2) → ℂ) (hf : ∀ t U, f t (flipLinks U) = f t U)
    (r : ℝ) (hr : r * r = 1) (G : BField N 3) (x y : PField N 3) :
    let U := merge G x (reflectHalf N 3 y)
    combined b β c f r U + combined b β c f r ((if b then flipLinks 1 else 1) * U) =
      (W0 β c G : ℂ) * ∑ s, ∑ t,
        (coeff b β c r G x s * coeff b β c r G y t : ℂ) * f (s == t) U := by
  have he (t) : f t (merge (flipBoundary G) x (reflectHalf N 3 y)) =
      f t (merge G x (reflectHalf N 3 y)) := by rw [← flip_merge, hf]
  have hr' : (r : ℂ) ^ 2 = 1 := by rw [sq, ← Complex.ofReal_mul, hr, Complex.ofReal_one]
  cases b <;>
    simp [combined, boxWeight, coeff, flip_mul, flip_merge, he,
      wilson_reflected_factor β hc, corner_reflected_factor β hc, W0_flip, flipBoundary_twice] <;>
    ring_nf <;> rw [hr'] <;> ring

end Haar

open Haar in
theorem haarTwist : HaarTwist := by
  intro N b β c f hc hf hb hflip hgram
  let A := fun U => (wilsonWeight β c U : ℂ) * f true U
  let B := fun U => (boxWeight b β c U : ℂ) * f false U
  obtain ⟨ha, C, hC⟩ := weighted_bound β hc (hf true) (hb true)
  obtain ⟨hd, D, hD⟩ := box_bound b β hc (hf false) (hb false)
  have hiA : Integrable A (gaugeMeasure (N*2)) :=
    Integrable.of_bound ha.aestronglyMeasurable C (Eventually.of_forall hC)
  have hiB : Integrable B (gaugeMeasure (N*2)) :=
    Integrable.of_bound hd.aestronglyMeasurable D (Eventually.of_forall hD)
  have pos (r : ℝ) (hr : r * r = 1) :
      0 ≤ (∫ U, A U ∂gaugeMeasure (N*2)).re + r * (∫ U, B U ∂gaugeMeasure (N*2)).re := by
    suffices hp : 0 ≤ (∫ U, combined b β c f r U ∂gaugeMeasure (N*2)).re by
      change 0 ≤ (∫ U, A U + (r : ℂ) * B U ∂gaugeMeasure (N*2)).re at hp
      rw [integral_add hiA (hiB.const_mul _), integral_const_mul, Complex.add_re,
        Complex.re_ofReal_mul] at hp
      exact hp
    refine translate_nonneg (F:=combined b β c f r) (ha.add (measurable_const.mul hd)) (C + ‖(r : ℂ)‖ * D) ?_
      (if b then flipLinks 1 else 1) ?_
    · intro U
      refine (norm_add_le _ _).trans (add_le_add (hC U) ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hD U) (norm_nonneg _)
    · intro G k ξ
      let e := (Fintype.equivFin (Fin k × Bool)).symm
      let a := fun i : Fin k × Bool => coeff b β c r G (ξ i.1) i.2
      let K := fun i j : Fin k × Bool =>
        (a i * a j : ℂ) * f (i.2 == j.2) (merge G (ξ i.1) (reflectHalf N 3 (ξ j.1)))
      obtain ⟨v, hv, he⟩ := hgram _ (fun i => (e i).2) _ _ (a ∘ e)
        (glued_merge G fun i => ξ (e i).1)
      change (∑ i, ∑ j, K (e i) (e j)) = (v : ℂ) at he
      rw [doubled_sum K e] at he
      have hp := mul_nonneg (Complex.zero_le_real.mpr (W0_nonneg β c hc.nonneg G))
        (Complex.zero_le_real.mpr hv)
      rw [← he] at hp
      simp only [combined_merge b β hc f hflip r hr]
      simpa only [Finset.mul_sum, K, a] using hp
  change |(∫ U, B U ∂gaugeMeasure (N*2)).re| ≤ (∫ U, A U ∂gaugeMeasure (N*2)).re
  exact abs_le.mpr ⟨by linarith [pos 1 (by norm_num)], by linarith [pos (-1) (by norm_num)]⟩

end
end TargetReconstruction.Step05
