import ActualOldNativeCurvatureAdjointCore432
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix BigOperators
local notation "Ad" => actualOldNativeAdjointReal432
theorem actualOldNativeAdjointEntryAbs432(u:SU2)(a b:Fin 3):|Ad u a b|≤1:=by
  have h:=congrArg (fun M:Matrix (Fin 3) (Fin 3) ℝ=>M b b) (actualOldNativeAdjointRealLeft432 u)
  have hs:∑i:Fin 3,(Ad u i b)^2=1:=by simpa only [Matrix.mul_apply,Matrix.transpose_apply,pow_two,Matrix.one_apply,if_true] using h
  have hle:(Ad u a b)^2≤1:=by
    rw [←hs]
    exact Finset.single_le_sum (f:=fun i:Fin 3=>(Ad u i b)^2) (fun i _=>sq_nonneg _) (Finset.mem_univ a)
  exact abs_le_of_sq_le_sq (by simpa only [one_pow] using hle) (by norm_num)


end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAdjointEntryAbs432
