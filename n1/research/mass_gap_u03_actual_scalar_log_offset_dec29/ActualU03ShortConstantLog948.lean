import Mathlib

/-! Original reset §2: c_i=f_i(1) at the actual root. The
countable row is absolutely summable before adding the scalar
offset; no totalized sum without summability. -/
noncomputable section
namespace XuGap.ActualU03ShortConstantLog948
open scoped BigOperators
variable {Site Λ : Type*} [Fintype Site]

theorem actual_short_constant (f:Site→Λ→ℝ)
    (α:ℝ) (hs:∀ o,Summable (fun l=>|f o l|))
    (hbound:∀ o,∑' l,|f o l| ≤ α) :
    |∑ o,∑' l,f o l|≤(Fintype.card Site:ℝ)*α := by
  calc
    _ ≤ ∑ o,|∑' l,f o l|:=Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ o,α := by
      apply Finset.sum_le_sum
      intro o _
      have hn : Summable (fun l:Λ=>‖f o l‖) := by simpa only [Real.norm_eq_abs] using hs o
      have h:=norm_tsum_le_tsum_norm hn
      exact (by simpa only [Real.norm_eq_abs] using h : |∑' l,f o l|≤∑' l,|f o l|).trans (hbound o)
    _ = _ := by simp

end XuGap.ActualU03ShortConstantLog948
end

#print axioms XuGap.ActualU03ShortConstantLog948.actual_short_constant
