import ChargeLimit.FourthLocal

/-! Linear combinations, scalar evaluations and translation on the unit chart. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

open Laplace.Probe (residual residual_smooth residual_vanishes compact pull)
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f g : E → ℝ} {x : E} {A B K L : ℝ} {m : ℕ}

lemma Through.add (h : Through m f x A K) (i : Through m g x B K) :
    Through m (fun z => f z + g z) x (A+B) K := by
  refine ⟨h.smooth.add i.smooth,add_nonneg h.a i.a,h.k,fun n hn => ?_⟩
  change ‖iteratedFDeriv ℝ n (f+g) x‖ ≤ _
  rw [iteratedFDeriv_add_apply (contDiff_infty.mp h.smooth n).contDiffAt
    (contDiff_infty.mp i.smooth n).contDiffAt,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.norm n hn) (i.norm n hn))

lemma Through.scale (h : Through m f x A K) (b : ℝ) :
    Through m (fun z => b * f z) x (|b| * A) K := by
  refine ⟨contDiff_const.mul h.smooth,mul_nonneg (abs_nonneg _) h.a,h.k,fun n hn => ?_⟩
  change ‖iteratedFDeriv ℝ n (b • f) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (contDiff_infty.mp h.smooth n).contDiffAt,
    norm_smul,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.norm n hn) (abs_nonneg _)

lemma Through.first (h : Through 4 f x A 1) (Y : E) :
    |fderiv ℝ f x Y| ≤ A * ‖Y‖ := by
  have ht := h.norm 1 (by decide)
  rw [norm_iteratedFDeriv_one,one_pow,mul_one] at ht
  exact ((fderiv ℝ f x).le_opNorm Y).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))

lemma Through.hess (h : Through 4 f x A K) (y z : E) :
    |Chart.hessian f x y z| ≤ A * K^2 * ‖y‖ * ‖z‖ := by
  have ht := h.norm 2 (by decide)
  rw [← norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one] at ht
  exact ((Chart.hessian f x y).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right (((Chart.hessian f x).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right ht (norm_nonneg _))) (norm_nonneg _))

lemma translate_bound [FiniteDimensional ℝ E] (m : ℕ) (hg : ContDiff ℝ ∞ g) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : E, ‖x‖ ≤ 1 → ∀ y : E, ‖y‖ ≤ 1 →
      Through m (fun z => g (z+y)) x C 1 := by
  obtain ⟨C,hC,h⟩ := localWeight (m:=m) (g:=fun p : E × E => g (p.1+p.2))
    (hg.comp (contDiff_fst.add contDiff_snd))
  exact ⟨C,hC,fun x hx y hy => h x hx y (hy.trans (by norm_num))⟩

end ChargeLimit.BoxLaw
