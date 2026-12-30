import OddLeibniz
import OddTail

/-!
# Small-radius parameter bounds for support-preserving truncation
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

theorem scale_bound (χ : Test) (a : ℝ) (ha : 0 < a) (up : a ≤ 1) (n : ℕ) (x : E4) :
    ‖iteratedFDeriv ℝ n (fun y => χ (a • y)) x‖ ≤ SchwartzMap.seminorm ℂ 0 n χ := by
  have h := congrFun (iteratedFDeriv_comp_const_smul (𝕜 := ℝ) (i := n) a (χ.smooth n)) x
  rw [h, norm_smul, norm_pow, Real.norm_eq_abs, abs_of_pos ha]
  apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ha.le up)).trans
  simpa using SchwartzMap.le_seminorm ℂ 0 n χ (a • x)

theorem cut_bound (χ f : Test) (a : ℝ) (ha : 0 < a) (up : a ≤ 1)
    (c : ∀ x, ‖x‖ ≤ 1 → χ x = 1) (k n : ℕ) :
    SchwartzMap.seminorm ℂ k n (f-cut χ f a ha) ≤
      a * (SchwartzMap.seminorm ℂ (k+1) n f + cost χ f (k+1) n) := by
  have h := product_bound χ f (cut χ f a ha) (k+1) n (fun x => χ (a • x))
    (χ.smooth'.comp (contDiff_const_smul a)) (scale_bound χ a ha up) (cut_value χ f a ha)
  apply (tail_gain _ a ha (cut_tail χ f a ha c) k n).trans
  exact mul_le_mul_of_nonneg_left
    ((map_sub_le_add (SchwartzMap.seminorm ℂ (k+1) n) _ _).trans (add_le_add le_rfl h)) ha.le

#print axioms OddLocal.scale_bound
#print axioms OddLocal.cut_bound
end OddLocal
