import TargetReconstruction.Energy.Slope.Rectangle

/-! Port to Lean 4.32 of `n1/research/overlap_energy_selection_20261231/SlopeSelection/Roof.lean` (#2368, Guo Shaoyang, assisted by GPT-6.3 Astra).

 The guard is needed only at the two endpoints chosen for a comparison. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open Complex (I)

structure Lifts (l r h K : ℝ) (G g : ℝ → ℝ) where
  U : ℂ → ℂ
  V : ℂ → ℂ
  height : 0 < h
  hol₁ : DifferentiableOn ℂ U (panel l r h)
  hol₂ : DifferentiableOn ℂ V (panel l r h)
  re₁ : ∀ z ∈ panel l r h, 1 ≤ (U z).re
  re₂ : ∀ z ∈ panel l r h, 1 ≤ (V z).re
  data : ∀ x ∈ Icc l r, (flow (U x) (V x)).re = g x
  top : ∀ x ∈ Icc l r, ‖U (x + (h : ℂ)*I)‖ + ‖V (x + (h : ℂ)*I)‖ ≤ K
  guard : ∀ x ∈ Icc l r, ∀ y ∈ Ioc 0 h,
    ‖U (x + (y : ℂ)*I)‖ + ‖V (x + (y : ℂ)*I)‖ ≤ G x * y^(-1/4 : ℝ)

def toll (l r h K M : ℝ) := 20 * (K^2 * (r-l) + 2 * M^2 * side h)

variable {l r h K M a b p : ℝ} {G g : ℝ → ℝ}

def cost (f : Lifts l r h K G g) (p : ℝ) (z : ℂ) := excess p (f.U z) (f.V z)

theorem cost_holo (f : Lifts l r h K G g) (p : ℝ) :
    DifferentiableOn ℂ (cost f p) (panel l r h) :=
  excess_holo f.hol₁ f.hol₂ f.re₁ f.re₂ p

theorem cost_estimate (f : Lifts l r h K G g) (hp : 0 < p)
    (hl : l ≤ a) (hab : a ≤ b) (hr : b ≤ r) (ma : G a ≤ M) (mb : G b ≤ M) :
    ‖∫ x : ℝ in a..b, cost f p x‖ ≤ p * toll l r h K M := by
  have v (x : ℝ) (hx : x ∈ Icc l r) (mx : G x ≤ M) :
      ‖∫ y : ℝ in (0 : ℝ)..h, cost f p (x + (y : ℂ)*I)‖ ≤ 20*p*M^2*side h := by
    apply vertical f.height hp
    intro y hy
    have hz := pt_mem hx (Ioc_subset_Icc_self hy)
    refine (excess_bound hp (f.re₁ _ hz) (f.re₂ _ hz)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    exact (f.guard x hx y hy).trans (mul_le_mul_of_nonneg_right mx
      (Real.rpow_nonneg hy.1.le _))
  have t : ‖∫ x : ℝ in a..b, cost f p (x + (h : ℂ)*I)‖ ≤ 20*p*K^2*(r-l) := by
    apply le_trans (b := 20*p*K^2*|b-a|)
    · apply intervalIntegral.norm_integral_le_of_norm_le_const
      rw [uIoc_of_le hab]
      intro x hx
      have hi := Icc_subset_Icc hl hr (Ioc_subset_Icc_self hx)
      have hz := pt_mem hi (right_mem_Icc.mpr f.height.le)
      exact (excess_bound hp (f.re₁ _ hz) (f.re₂ _ hz)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (f.top x hi) _) (by positivity))
    · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  apply (three_sides f.height hl hab hr (cost_holo f p)).trans
  refine (add_le_add (add_le_add t (v b ⟨hl.trans hab, hr⟩ mb))
    (v a ⟨hl, hab.trans hr⟩ ma)).trans ?_
  unfold toll
  exact le_of_eq (by ring)

theorem slope_cont (f : Lifts l r h K G g) : ContinuousOn g (Icc l r) := by
  have t := f.hol₁.continuousOn.comp Complex.continuous_ofReal.continuousOn
    (show MapsTo Complex.ofReal (Icc l r) (panel l r h) from fun _ hx => bottom_mem hx f.height)
  have s := f.hol₂.continuousOn.comp Complex.continuous_ofReal.continuousOn
    (show MapsTo Complex.ofReal (Icc l r) (panel l r h) from fun _ hx => bottom_mem hx f.height)
  exact (Complex.continuous_re.comp_continuousOn
    (continuousOn_const.mul (t.sub s))).congr (fun x hx => (f.data x hx).symm)

theorem toll_nonneg (hl : l ≤ r) (h K M : ℝ) : 0 ≤ toll l r h K M := by
  unfold toll side
  have := sub_nonneg.mpr hl
  positivity

end SlopeSelection
