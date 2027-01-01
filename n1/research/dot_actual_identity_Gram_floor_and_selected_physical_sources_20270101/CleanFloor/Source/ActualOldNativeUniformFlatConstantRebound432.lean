import ActualOldNativeAllColorPatchRebound432

/-! One fixed actual physical patch-radius bound B supplies an
explicit common flat norm constant for internal and actual rooted
crossing rows. No independently assumed hFlat constant. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
noncomputable section
def actualOldNativeUniformFlatConstant432(B:ℕ)(cd κ:ℝ):ℝ:=
  768*((1+4*(B:ℝ))*(actualOldNativeUniformPatchR432 B:ℝ)^2)^2/cd+768/κ

theorem actualOldNativeUniformFlatConstantPos432(B:ℕ)(cd κ:ℝ)(hcd:0<cd)(hκ:0<κ):
    0<actualOldNativeUniformFlatConstant432 B cd κ:=by
  unfold actualOldNativeUniformFlatConstant432
  positivity

theorem actualOldNativeUniformInternalFlatConstant432(L B:ℕ)(cd κ:ℝ)(hcd:0<cd)(hκ:0<κ)
    (hB:4*(L-1)≤B):
    384*((1+2*(4*(L-1):ℕ))*((12*(4*(L-1))+1:ℕ):ℝ)^2)^2/cd≤
      actualOldNativeUniformFlatConstant432 B cd κ:=by
  have h0:((4*(L-1):ℕ):ℝ)≤B:=by exact_mod_cast hB
  have h1:1+2*((4*(L-1):ℕ):ℝ)≤1+4*(B:ℝ):=by linarith
  have h2:((12*(4*(L-1))+1:ℕ):ℝ)≤actualOldNativeUniformPatchR432 B:=by
    exact_mod_cast (show 12*(4*(L-1))+1≤actualOldNativeUniformPatchR432 B by
      unfold actualOldNativeUniformPatchR432; omega)
  unfold actualOldNativeUniformFlatConstant432
  have he:384*((1+2*(4*(L-1):ℕ))*((12*(4*(L-1))+1:ℕ):ℝ)^2)^2/cd≤
    768*((1+4*(B:ℝ))*(actualOldNativeUniformPatchR432 B:ℝ)^2)^2/cd:=by
    gcongr <;> norm_num
  exact he.trans (le_add_of_nonneg_right (by positivity))

variable {N:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]{J L:ℕ}
theorem actualOldNativeUniformCrossingFlatConstant432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(B:ℕ)(cd κ:ℝ)
    (hcd:0<cd)(hκ:0<κ)(hB:actualOldRecordTreePatchRadius432 D≤B):
    768*((1+4*(actualFirstRecordPairMax432 D:ℝ)+L+2*(4*(L-1):ℕ))*
      ((12*actualOldRecordTreePatchRadius432 D+1:ℕ):ℝ)^2)^2/cd+768/κ≤
      actualOldNativeUniformFlatConstant432 B cd κ:=by
  have hb:((L+actualOldRecordSiteLiftMax432 D+actualFirstRecordPairMax432 D+4*(L-1):ℕ):ℝ)≤B:=by
    exact_mod_cast hB
  have hL:((L:ℕ):ℝ)≥0:=by positivity
  have hp:((actualFirstRecordPairMax432 D:ℕ):ℝ)≥0:=by positivity
  have hz:((actualOldRecordSiteLiftMax432 D:ℕ):ℝ)≥0:=by positivity
  have ht:((4*(L-1):ℕ):ℝ)≥0:=by positivity
  have h1:1+4*(actualFirstRecordPairMax432 D:ℝ)+L+2*(4*(L-1):ℕ)≤1+4*(B:ℝ):=by
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_add] at hb
    linarith
  have h2:((12*actualOldRecordTreePatchRadius432 D+1:ℕ):ℝ)≤actualOldNativeUniformPatchR432 B:=by
    exact_mod_cast (show 12*actualOldRecordTreePatchRadius432 D+1≤actualOldNativeUniformPatchR432 B by
      unfold actualOldNativeUniformPatchR432; omega)
  unfold actualOldNativeUniformFlatConstant432
  gcongr

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeUniformCrossingFlatConstant432
#print axioms Step17Source.Occupied.Marked.actualOldNativeUniformInternalFlatConstant432
