import XuGap.TimeApproximation
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Group.Quotient

/-!
# Xu D.3. Uniqueness from an open time interval for a smooth upper boundary
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

def upperTime : Set ℂ := {z | 0 ≤ z.im}

omit [CompleteSpace X] in
theorem boundary_derivative {f : ℂ → X} {x : ℝ} {v : X}
    (hd : HasDerivWithinAt f v upperTime (x : ℂ))
    (hz : ∀ᶠ t : ℝ in 𝓝 x, f t = 0) : v = 0 := by
  have ht : Tendsto Complex.ofReal (𝓝[≠] x) (𝓝[upperTime \ {(x:ℂ)}] (x:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousAt.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact ⟨show 0 ≤ (t:ℂ).im from le_rfl,fun he => ht (Complex.ofReal_injective he)⟩
  refine tendsto_nhds_unique ((hasDerivWithinAt_iff_tendsto_slope.mp hd).comp ht) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hz.filter_mono nhdsWithin_le_nhds] with t h
  simp [Function.comp_def,slope_def_module,h,hz.self_of_nhds]

theorem upper_unique {f : ℂ → X} {r : ℝ} (hr : 0 < r)
    (hd : ∀ z ∈ upperTime, ∃ v, HasDerivWithinAt f v upperTime z)
    (hz : ∀ t : ℝ, |t| < r → f t = 0) (z : ℂ) (hp : 0 < z.im) : f z = 0 := by
  let U := {w : ℂ | 0 < w.im} ∪ ({w : ℂ | -r < w.re} ∩ {w : ℂ | w.re < r})
  have ho : IsOpen U := (isOpen_lt continuous_const Complex.continuous_im).union
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const))
  have hc : IsPreconnected U := IsPreconnected.union Complex.I
    (by simp) (by simp [hr]) (convex_halfSpace_im_gt 0).isPreconnected
    ((convex_halfSpace_re_gt (-r)).inter (convex_halfSpace_re_lt r)).isPreconnected
  let F (w : ℂ) := if 0 ≤ w.im then f w else 0
  have ha : DifferentiableOn ℂ F U := by
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    rcases lt_trichotomy 0 w.im with h | h | h
    · obtain ⟨v,hv⟩ := hd w h.le
      have hm : upperTime ∈ 𝓝 w := Filter.mem_of_superset
        (Complex.continuous_im.continuousAt.eventually (lt_mem_nhds h))
        (fun a ha => show 0 ≤ a.im from le_of_lt ha)
      exact ((hv.hasDerivAt hm).congr_of_eventuallyEq
        (by filter_upwards [hm] with a ha; exact if_pos ha)).differentiableAt
    · obtain ⟨v,hv⟩ := hd w h.le
      have hs : |w.re| < r := abs_lt.mpr (hw.resolve_left (not_lt.mpr h.ge))
      have he : (w.re : ℂ) = w := Complex.ext rfl h
      have hn : ∀ᶠ t : ℝ in 𝓝 w.re, f t = 0 := by
        filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hs)] with t ht
        exact hz t ht
      have hv0 := boundary_derivative (f := f) (x := w.re) (v := v) (by rwa [he]) hn
      have hw0 : F w = 0 := by rw [show F w = f w from if_pos h.le, ← he]; exact hz _ hs
      subst v
      have h₁ : HasDerivWithinAt F 0 upperTime w :=
        hv.congr (fun _ ha => if_pos ha) (if_pos h.le)
      have h₂ : HasDerivWithinAt F 0 upperTimeᶜ w :=
        (hasDerivWithinAt_const _ _ _).congr (fun _ ha => if_neg ha) hw0
      exact ((h₁.union h₂).hasDerivAt (by simp)).differentiableAt
    · exact (differentiableAt_const (0 : X)).congr_of_eventuallyEq (by
        filter_upwards [Complex.continuous_im.continuousAt.eventually (gt_mem_nhds h)] with a ha
        exact if_neg (not_le.mpr ha))
  have he : F =ᶠ[𝓝 (-Complex.I)] (fun _ => 0) := by
    filter_upwards [Complex.continuous_im.continuousAt.eventually (gt_mem_nhds
      (by simp : (-Complex.I).im < 0))] with a ha
    exact if_neg (not_le.mpr ha)
  have h := (ha.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const hc (show -Complex.I ∈ U by simp [U,hr]) he
    (show z ∈ U from Or.inl hp)
  exact (if_pos hp.le : F z = f z).symm.trans h

#print axioms XuGap.boundary_derivative
#print axioms XuGap.upper_unique

end XuGap
