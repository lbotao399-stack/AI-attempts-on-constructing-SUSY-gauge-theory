import BalanceMixed
import GoT.Lib.Band

/-!
# Compact truncation preserving the original support
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

open Set Filter Topology

def dilate (χ : Test) (a : ℝ) (ha : 0 < a) : Test :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 a ha.ne') : E4 ≃L[ℝ] E4) χ

def cut (χ f : Test) (a : ℝ) (ha : 0 < a) : Test :=
  SchwartzMap.smulLeftCLM ℂ (⇑(dilate χ a ha)) f

theorem cut_value (χ f : Test) (a : ℝ) (ha : 0 < a) (x : E4) :
    cut χ f a ha x = χ (a • x) * f x :=
  SchwartzMap.smulLeftCLM_apply_apply (dilate χ a ha).hasTemperateGrowth f x

theorem cut_support (χ f : Test) (a : ℝ) (ha : 0 < a) :
    tsupport (cut χ f a ha) ⊆ tsupport f := by
  rw [show (⇑(cut χ f a ha)) = fun x => χ (a • x) * f x from funext (cut_value χ f a ha)]
  exact tsupport_mul_subset_right

theorem cut_compact (χ f : Test) (a : ℝ) (ha : 0 < a) (c : HasCompactSupport χ) :
    HasCompactSupport (cut χ f a ha) := by
  have i : tsupport (cut χ f a ha) ⊆ (fun y : E4 => a⁻¹ • y) '' tsupport χ := by
    apply closure_minimal _ (IsCompact.image c (continuous_const.smul continuous_id)).isClosed
    intro x hx
    refine ⟨a • x, subset_tsupport χ ?_,inv_smul_smul₀ ha.ne' x⟩
    intro hz
    exact hx (by rw [cut_value, hz, zero_mul])
  exact (IsCompact.image c (continuous_const.smul continuous_id)).of_isClosed_subset
    (isClosed_tsupport _) i

theorem cut_tail (χ f : Test) (a : ℝ) (ha : 0 < a)
    (c : ∀ x, ‖x‖ ≤ 1 → χ x = 1) :
    tsupport (f - cut χ f a ha) ⊆ {x : E4 | 1 ≤ a * ‖x‖} := by
  apply closure_minimal _ (isClosed_le continuous_const (continuous_const.mul continuous_norm))
  intro x hx
  by_contra! h
  have m : ‖a • x‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    exact (not_le.mp h).le
  exact hx (by rw [SchwartzMap.sub_apply, cut_value, c _ m, one_mul, sub_self])

#print axioms OddLocal.dilate
#print axioms OddLocal.cut
#print axioms OddLocal.cut_value
#print axioms OddLocal.cut_support
#print axioms OddLocal.cut_compact
#print axioms OddLocal.cut_tail
end OddLocal
