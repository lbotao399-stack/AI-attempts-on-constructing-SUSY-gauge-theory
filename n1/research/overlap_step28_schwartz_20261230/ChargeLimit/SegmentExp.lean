import ChargeLimit.SegmentRules

/-! An exponential four-jet with the first derivative estimated separately from the higher derivatives. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

open Laplace.Probe (residual residual_smooth residual_vanishes compact pull)
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f g : E → ℝ} {x : E} {A B K L : ℝ} {m : ℕ}

lemma Through.negative_exp (h : Through 4 f x A 1) (hk : 1 ≤ K)
    (ha : A ≤ K^2) (hf : ‖fderiv ℝ f x‖ ≤ K) :
    Through 4 (fun z => Real.exp (-f z)) x (24 * Real.exp (-f x)) K := by
  let g : E → ℝ := fun z => -f z
  have he := h.scale (-1)
  have hg : Through 4 g x A 1 := by simpa [g] using he
  have hb (n : ℕ) (hn : 1 ≤ n) (h4 : n ≤ 4) :
      ‖iteratedFDeriv ℝ n g x‖ ≤ K^n := by
    by_cases hi : n = 1
    · subst n
      rw [norm_iteratedFDeriv_one,pow_one]
      unfold g
      rw [fderiv_fun_neg,norm_neg]
      exact hf
    have hh := hg.norm n h4
    rw [one_pow,mul_one] at hh
    exact ((hh.trans ha).trans (pow_le_pow_right₀ hk (by omega)))
  have hd := Through.exp (m:=4) hg.smooth (zero_le_one.trans hk) hb
  norm_num [Nat.factorial] at hd
  exact hd

lemma Through.exp_difference (hf : ContDiff ℝ ∞ f) (h : ∀ z, ‖z‖ ≤ ‖x‖ →
    ‖fderiv ℝ f z‖ ≤ K) :
    Real.exp (-f x) ≤ Real.exp (-f 0) * Real.exp (K * ‖x‖) := by
  have he := Laplace.Probe.variation hf (x:=0) (y:=x) (r:=‖x‖) (B:=K)
    (fun z hz => h z (by rwa [sub_zero] at hz)) (by rw [sub_zero])
  rw [sub_zero,Real.norm_eq_abs] at he
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [(abs_le.mp he).1]

end ChargeLimit.BoxLaw
