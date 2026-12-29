import XuGap.ActualStationaryAPSpinCocycle948

/-! Actual aligned coarse/fine lattice lift. Scaling a selected
coarse path by the blocking length leaves its AP winding exactly
unchanged. No identification of nonaligned fine paths is made. -/
noncomputable section
namespace XuGap.ActualStationaryAPScale948
open XuGap.ActualNativeHaarWeights XuGap.ActualNativeTorusWeight
open XuGap.ActualStationaryAPSpinCocycle948
variable {n m:ℕ} [NeZero n] [NeZero m]

def scaleSite (m:ℕ) (x:Site n):Site (n*m):=fun i=>((x i).val*m:ℕ)
def scaleIndex (m:ℕ) (r:Index):Index:=fun i=>(m:ℤ)*r i

theorem scale_val (x:Site n) (i:Fin 4): (scaleSite m x i).val=(x i).val*m:=by
  unfold scaleSite
  exact ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_right (ZMod.val_lt (x i)) (NeZero.pos m))

omit [NeZero m] in
theorem scale_shift (x:Site n) (r:Index):
    torusShift (n*m) (scaleSite m x) (scaleIndex m r)=scaleSite m (torusShift n x r):=by
  funext i
  -- Multiply before casting so the scale factor is on the full winding.
  have hh':((n*m:ℕ):ℤ)*wind x r i=
      ((x i).val*m:ℕ)+(m:ℤ)*r i-((torusShift n x r i).val*m:ℕ):=by
    push_cast
    linear_combination (m:ℤ)*(wind_num x r i)
  have he:=congrArg (fun a:ℤ=>(a:ZMod (n*m))) hh'
  simp only [Int.cast_mul,Int.cast_natCast,Int.cast_add,Int.cast_sub,ZMod.natCast_self,zero_mul] at he
  simpa [torusShift,scaleSite,scaleIndex,Int.cast_mul,Int.cast_natCast] using (sub_eq_zero.mp he.symm)

theorem scale_wind (x:Site n) (r:Index) (i:Fin 4):
    wind (scaleSite m x) (scaleIndex m r) i=wind x r i:=by
  apply mul_left_cancel₀ (show ((n*m:ℕ):ℤ)≠0 by exact_mod_cast NeZero.ne (n*m))
  rw [wind_num,scale_shift,scale_val,scale_val]
  unfold scaleIndex
  push_cast
  linear_combination -(m:ℤ)*(wind_num x r i)

theorem scale_sign (ap:Fin 4→Bool) (x:Site n) (r:Index):
    apSign ap (scaleSite m x) (scaleIndex m r)=apSign ap x r:=by
  simp [apSign,windingSum,scale_wind]

end XuGap.ActualStationaryAPScale948
end
#print axioms XuGap.ActualStationaryAPScale948.scale_val
#print axioms XuGap.ActualStationaryAPScale948.scale_shift
#print axioms XuGap.ActualStationaryAPScale948.scale_wind
#print axioms XuGap.ActualStationaryAPScale948.scale_sign
