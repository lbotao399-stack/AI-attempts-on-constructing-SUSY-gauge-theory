import ChargeLimit.FourthProduct

/-! Horizontal estimates for residuals and for compact local factors. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

open Laplace.Probe (residual residual_smooth residual_vanishes compact pull)
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f g : E → ℝ} {x : E} {A B K L : ℝ} {m : ℕ}

lemma Through.rescale (h : Through m g x B 1) (ha : |g x| ≤ A) (hk : 1 ≤ K) (hm : B ≤ A*K) :
    Through m g x A K := by
  have hn := (abs_nonneg _).trans ha
  refine ⟨h.smooth,hn,zero_le_one.trans hk,?_⟩
  intro n hh
  by_cases hz : n = 0
  · subst n
    rwa [norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_zero,mul_one]
  have hg := h.norm n hh
  rw [one_pow,mul_one] at hg
  exact (hg.trans hm).trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hk hz) hn)

variable {g : E × F → ℝ}

lemma perFace (hg : ContDiff ℝ ∞ g) (b : F → ℝ) (hb : ∀ y, 0 ≤ b y)
    (h : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖x‖ ≤ 1 → ∀ y : F, ‖y‖ ≤ 4 →
      ‖iteratedFDeriv ℝ n (fun z => g (z,y)) x‖ ≤ C * b y) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : E, ‖x‖ ≤ 1 → ∀ y : F, ‖y‖ ≤ 4 →
      Through m (fun z => g (z,y)) x (C * b y) 1 := by
  choose C hC hq using h
  have hs : 0 ≤ ∑ n ∈ Finset.range (m+1), C n := Finset.sum_nonneg fun i _ => hC i
  refine ⟨1 + ∑ n ∈ Finset.range (m+1), C n, le_add_of_nonneg_right hs,fun x hx y hy =>
    ⟨hg.comp (contDiff_id.prodMk contDiff_const),mul_nonneg (by positivity) (hb y),
      zero_le_one,fun n hn => ?_⟩⟩
  rw [one_pow,mul_one]
  exact (hq n x hx y hy).trans (mul_le_mul_of_nonneg_right
    ((Finset.single_le_sum (f:=C) (fun i _ => hC i) (Finset.mem_range.mpr (by omega : n < m+1))).trans
      (le_add_of_nonneg_left zero_le_one)) (hb _))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma localWeight (hg : ContDiff ℝ ∞ g) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : E, ‖x‖ ≤ 1 → ∀ y : F, ‖y‖ ≤ 4 →
      Through m (fun z => g (z,y)) x C 1 := by
  simpa only [mul_one] using perFace hg (fun _ => 1) (fun _ => zero_le_one)
    (by simpa only [mul_one] using fun n => compact n hg)

lemma localEnergy (hg : ContDiff ℝ ∞ g) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : E, ‖x‖ ≤ 1 → ∀ y : F, ‖y‖ ≤ 4 →
      Through m (fun z => residual g (z,y)) x (C * ‖y‖^2) 1 :=
  perFace (residual_smooth hg) _ (fun _ => sq_nonneg _)
    fun n => (residual_vanishes hg).estimate n (residual_smooth hg)

end ChargeLimit.BoxLaw
