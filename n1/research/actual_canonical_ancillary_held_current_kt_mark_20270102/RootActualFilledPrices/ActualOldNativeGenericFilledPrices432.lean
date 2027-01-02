import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
namespace Step17Source.Occupied.Marked
noncomputable section
/-- Selected rows use the actual held current; unselected rows are filled
by the original true residual solely for the annular comparison. -/
def actualOldNativeGenericFilledCurrent432(s:Bool)(F cur:ℝ):ℝ:=
  if s then cur else Real.sqrt (1/384:ℝ)*F
theorem actualOldNativeGenericFilledSelected432(s:Bool)(F cur:ℝ)(hs:s=true):
    actualOldNativeGenericFilledCurrent432 s F cur=cur:=by
  simp [actualOldNativeGenericFilledCurrent432,hs]
theorem actualOldNativeGenericFilledPrices432(s:Bool)(F cur A E:ℝ)
    (hA:0≤A)(hE:0≤E)(hTrue:|F|≤A)
    (hErr:s=true→|F-cur/Real.sqrt (1/384:ℝ)|≤E):
    let aff:=actualOldNativeGenericFilledCurrent432 s F cur/Real.sqrt (1/384:ℝ)
    |F|≤A+E∧|aff|≤A+E∧|F-aff|≤E:=by
  intro aff
  refine ⟨hTrue.trans (by linarith),?_⟩
  by_cases hs:s=true
  · have h:aff=cur/Real.sqrt (1/384:ℝ):=by simp [aff,actualOldNativeGenericFilledCurrent432,hs]
    have he:|F-aff|≤E:=by rw [h]; exact hErr hs
    refine ⟨?_,he⟩
    rw [show aff=F-(F-aff) by ring]
    exact (abs_sub _ _).trans (add_le_add hTrue he)
  · have h:aff=F:=by
      unfold aff actualOldNativeGenericFilledCurrent432
      rw [if_neg hs,mul_div_cancel_left₀ _ (by positivity:Real.sqrt (1/384:ℝ)≠0)]
    rw [h,sub_self,abs_zero]
    exact ⟨hTrue.trans (by linarith),hE⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeGenericFilledSelected432
#print axioms Step17Source.Occupied.Marked.actualOldNativeGenericFilledPrices432
