import TargetReconstruction.Energy.Slope.Roof

/-! Port to Lean 4.32 of `n1/research/overlap_energy_selection_20261231/SlopeSelection/Inequality.lean` (#2368, Guo Shaoyang, assisted by GPT-6.3 Astra).

 A finite interval inequality. The data need no pointwise lower
bound on the slope, and the constant in front of the bad integral is
uniform over both analytic functions and all subintervals. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

def loss (l r : ℝ) (g : ℝ → ℝ) := ∫ x in l..r, clip (-g x)

def price (l r h K M p C : ℝ) (g : ℝ → ℝ) := p * toll l r h K M + C * loss l r g

variable {l r h K M a b p C : ℝ} {G g u : ℝ → ℝ}

theorem loss_nonneg (hl : l ≤ r) (g : ℝ → ℝ) : 0 ≤ loss l r g :=
  intervalIntegral.integral_nonneg hl (fun _ _ => clip_nonneg _)

theorem price_nonneg (hl : l ≤ r) (h K M : ℝ) (hp : 0 < p) (hc : 1 ≤ C)
    (g : ℝ → ℝ) : 0 ≤ price l r h K M p C g :=
  add_nonneg (mul_nonneg hp.le (toll_nonneg hl h K M))
    (mul_nonneg (zero_le_one.trans hc) (loss_nonneg hl g))

def Dominates (p C : ℝ) : Prop :=
  ∀ u v : ℂ, 1 ≤ u.re → 1 ≤ v.re →
  clip (flow u v).re ≤ (barrier p u v).re + C * clip (-(flow u v).re)

theorem interval_bound (f : Lifts l r h K G g) (d : ∀ x ∈ Icc l r, HasDerivAt u (g x) x)
    (hp : 0 < p) (hc : 1 ≤ C) (hc' : Dominates p C)
    (hl : l ≤ a) (hab : a ≤ b) (hr : b ≤ r) (ma : G a ≤ M) (mb : G b ≤ M) :
    (∫ x in a..b, clip (g x)) ≤ u b - u a + price l r h K M p C g := by
  have sub : [[a,b]] ⊆ Icc l r := by rw [uIcc_of_le hab]; exact Icc_subset_Icc hl hr
  have cont := slope_cont f
  have gi : IntervalIntegrable g volume a b := (cont.mono sub).intervalIntegrable
  have ni : IntervalIntegrable (fun x => clip (-g x)) volume l r := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (hl.trans (hab.trans hr))]
    exact clip_cont.comp_continuousOn cont.neg
  have ns : IntervalIntegrable (fun x => clip (-g x)) volume a b := ni.mono_set
    (by rw [uIcc_of_le (hl.trans (hab.trans hr))]; exact sub)
  have e : ContinuousOn (fun x : ℝ => cost f p x) [[a,b]] :=
    (cost_holo f p).continuousOn.comp Complex.continuous_ofReal.continuousOn
      (fun _ hx => bottom_mem (sub hx) f.height)
  have ei := (Complex.continuous_re.comp_continuousOn e).intervalIntegrable (μ := volume)
  have r₁ : (∫ x : ℝ in a..b, (cost f p x).re) ≤ p * toll l r h K M := by
    have t := Complex.reCLM.intervalIntegral_comp_comm (e.intervalIntegrable (μ := volume))
    exact (le_of_eq t).trans ((Complex.re_le_norm _).trans (cost_estimate f hp hl hab hr ma mb))
  have r₂ : (∫ x in a..b, clip (-g x)) ≤ loss l r g :=
    intervalIntegral.integral_mono_interval hl hab hr
      (Eventually.of_forall fun _ => clip_nonneg _) ni
  have r₃ := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => d x (sub hx)) gi
  apply (intervalIntegral.integral_mono_on hab
    ((clip_cont.comp_continuousOn (cont.mono sub)).intervalIntegrable)
    ((gi.add ei).add (ns.const_mul C)) ?_).trans
  · rw [intervalIntegral.integral_add (gi.add ei) (ns.const_mul C),
      intervalIntegral.integral_add gi ei, intervalIntegral.integral_const_mul, r₃]
    unfold price
    change u b - u a + (∫ x : ℝ in a..b, (cost f p x).re) + _ ≤ _
    linarith [mul_le_mul_of_nonneg_left r₂ (zero_le_one.trans hc)]
  · intro x hx
    have ht := Icc_subset_Icc hl hr hx
    have hz := bottom_mem ht f.height
    have t := hc' _ _ (f.re₁ _ hz) (f.re₂ _ hz)
    change clip (g x) ≤ g x + (cost f p x).re + C * clip (-g x)
    rw [cost, excess, Complex.sub_re, f.data x ht, add_sub_cancel]
    rwa [f.data x ht] at t

end SlopeSelection
