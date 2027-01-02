import HeldChart.Selection

/-! Exact real chart substitution with a signed or complex integrand, arbitrary measurable support and the actual ratio of normalized Haar densities. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff
open MeasureTheory Set
open scoped ENNReal

variable {J ι : Type} [Fintype J] [Fintype ι] (coord : J × Fin 3 ≃ ι)

variable [DecidableEq J] (s : Finset J) {g : ℝ} (a b : J → Fin 3 → ℝ) (V : J → SU2)

variable {S : Set (ι → ℝ)} (hg : 0 < g) (h : ∀ z ∈ S, active coord s g a V z)

omit [Fintype J] in
include hg h in
theorem change_inj : InjOn (change coord (row s g a b V)) S := by
  intro x hx y hy he
  apply (blocks coord).injective
  funext i
  have q := congrArg (fun z => blocks coord z i) he
  simp only [change_apply,row] at q
  by_cases m : i ∈ s
  · rw [if_pos m] at q
    exact shift_inj hg _ _ _ (h x hx i m) (h y hy i m) q
  simpa only [if_neg m,id_eq] using q

omit [Fintype J] [DecidableEq J] in
theorem factor_pos (z : ι → ℝ) (i : J) : 0 < factor coord g a V z i :=
  div_pos (density_pos _) (density_pos _)

include hg h in
theorem change_integral (hs : MeasurableSet S) (f : (ι → ℝ) → ℂ) :
    (∫ z in change coord (row s g a b V) '' S, f z) =
    ∫ z in S, ((∏ i ∈ s, factor coord g a V z i : ℝ) : ℂ) *
      f (change coord (row s g a b V) z) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs (fun x _ =>
    (change_diff coord s a b V hg x).hasFDerivAt.hasFDerivWithinAt)
    (change_inj coord s a b V hg h)]
  refine setIntegral_congr_fun hs (fun x hx => ?_)
  rw [change_det coord s a b V hg x (h x hx),
    abs_of_pos (Finset.prod_pos fun i _ => factor_pos coord a V x i), Complex.real_smul]

omit [Fintype J] in
theorem unchanged {i : J} (hi : i ∉ s) (z : ι → ℝ) :
    blocks coord (change coord (row s g a b V) z) i = blocks coord z i := by
  rw [change_apply,row,if_neg hi,id_eq]

omit [Fintype J] in
include hg in
theorem retained {i : J} (hi : i ∈ s) (z : ι → ℝ) :
    b i + g • blocks coord (change coord (row s g a b V) z) i =
      translation (V i) (a i + g • blocks coord z i) := by
  rw [change_apply,row,if_pos hi,return_mean hg]

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.change_inj
#print axioms XuGap.HeldChart.factor_pos
#print axioms XuGap.HeldChart.change_integral
#print axioms XuGap.HeldChart.unchanged
#print axioms XuGap.HeldChart.retained
