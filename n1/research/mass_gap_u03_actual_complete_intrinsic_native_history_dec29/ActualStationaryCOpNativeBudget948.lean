import XuGap.ActualStationaryCOpPretransport948
import XuGap.ActualStationaryNativeRosterCtor948

/-! True original COp pretransport source feeding the native
countable row constructor, with fixed internal factor12. -/
noncomputable section
namespace XuGap.ActualStationaryCOpNativeBudget948
open scoped Matrix BigOperators
open XuGap.ActualNativeColorMatrix XuGap.ActualNativeQColor
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativeTorusWeight
open XuGap.ActualStationaryGeneratedRoster948 XuGap.ActualStationaryNativeRoster948
open XuGap.ActualStationaryCountableNative948 XuGap.ActualStationaryNativeRosterCtor948
open XuGap.ActualStationaryCOpPretransport948
variable {n:ℕ} [NeZero n] {M L R:Type*}
local notation "Index" => FullIndex n
local notation "Blocks" => Site n → Site n → (L⊕R) → COp

theorem actual_COp_native_budget
    (A:Family Index M L 1) (B:Family Index M R 2) (u:M→ℂ)
    (F:Blocks) (r:Site n→Site n→L⊕R→ℕ) (w:Index→Index→L⊕R→Bool)
    (a T:ℝ)
    (hS:∀ x y,Summable (fun l=>‖F x y l‖*((1+(r x y l:ℝ))*Real.exp (a*r x y l))))
    (hrow:∀ x,∑ y,∑' l,‖F x y l‖*((1+(r x y l:ℝ))*Real.exp (a*r x y l))≤T)
    (hcol:∀ y,∑ x,∑' l,‖F x y l‖*((1+(r x y l:ℝ))*Real.exp (a*r x y l))≤T) :
    (∀ i j,Summable (fun l=>rootedCost a (actualZ F i j l) (nativeTerm A B u (actualR r) w i j l).radius)) ∧
    (∀ i,∑ j,∑' l,rootedCost a (actualZ F i j l) (nativeTerm A B u (actualR r) w i j l).radius≤12*T) ∧
    (∀ j,∑ i,∑' l,rootedCost a (actualZ F i j l) (nativeTerm A B u (actualR r) w i j l).radius≤12*T) := by
  simp_rw [native_term_radius]
  refine ⟨?_,?_,?_⟩
  · intro i j
    simpa [rootedCost,actualZ,actualR,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using hS i.1 j.1
  · intro i
    rw [actual_COp_row_count]
    exact mul_le_mul_of_nonneg_left (hrow i.1) (by norm_num)
  · intro j
    rw [actual_COp_col_count]
    exact mul_le_mul_of_nonneg_left (hcol j.1) (by norm_num)

end XuGap.ActualStationaryCOpNativeBudget948
end

#print axioms XuGap.ActualStationaryCOpNativeBudget948.actual_COp_native_budget
