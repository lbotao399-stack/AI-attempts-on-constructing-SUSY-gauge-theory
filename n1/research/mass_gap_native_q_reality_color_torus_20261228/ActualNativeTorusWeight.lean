import XuGap.ActualNativeHaarWeights
import Mathlib.Data.ZMod.Basic
namespace XuGap.ActualNativeTorusWeight
noncomputable section
open scoped BigOperators
open XuGap.ActualNativeHaarWeights

abbrev Site (n:ℕ):=Fin 4→ZMod n

def torusShift (n:ℕ) (x:Site n) (r:Index):Site n:=fun i=>x i+(r i:ZMod n)

theorem torusShift_zero (n:ℕ) (x:Site n):torusShift n x 0=x:=by funext i; simp [torusShift]

theorem torusShift_add (n:ℕ) (x:Site n) (r s:Index):
    torusShift n (torusShift n x r) s=torusShift n x (r+s):=by
  funext i
  simp [torusShift,add_assoc]

theorem indexLength_add_le (r s:Index):indexLength (r+s)≤ indexLength r+indexLength s:=by
  unfold indexLength
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  simp only [Pi.add_apply,Int.cast_add]
  exact abs_add_le (r i:ℝ) (s i:ℝ)

def indexNatLength (r:Index):ℕ:=∑ i:Fin 4,(r i).natAbs

theorem indexNatLength_cast (r:Index):(indexNatLength r:ℝ)=indexLength r:=by
  unfold indexNatLength indexLength
  push_cast
  simp [Int.cast_natAbs,Int.cast_abs]

theorem torusShift_onto (n:ℕ) [NeZero n] (x y:Site n):∃ r:Index,torusShift n x r=y:=by
  refine ⟨fun i=>(y i-x i).val,?_⟩
  funext i
  simp [torusShift,ZMod.natCast_zmod_val]

theorem torusLength_exists (n:ℕ) [NeZero n] (x y:Site n):
    ∃ m:ℕ,∃ r:Index,torusShift n x r=y ∧ indexNatLength r=m:=by
  obtain ⟨r,hr⟩:=torusShift_onto n x y
  exact ⟨indexNatLength r,r,hr,rfl⟩

def torusNatDist (n:ℕ) [NeZero n] (x y:Site n):ℕ:=by
  classical
  exact Nat.find (torusLength_exists n x y)

theorem torusNatDist_spec (n:ℕ) [NeZero n] (x y:Site n):
    ∃ r:Index,torusShift n x r=y ∧ indexNatLength r=torusNatDist n x y:=by
  classical
  unfold torusNatDist
  exact Nat.find_spec (torusLength_exists n x y)

theorem torusNatDist_le (n:ℕ) [NeZero n] (x y:Site n) (r:Index)
    (hr:torusShift n x r=y):torusNatDist n x y≤ indexNatLength r:=by
  classical
  unfold torusNatDist
  exact Nat.find_min' (torusLength_exists n x y) ⟨r,hr,rfl⟩

theorem torusNatDist_triangle (n:ℕ) [NeZero n] (x y z:Site n):
    torusNatDist n x z≤torusNatDist n x y+torusNatDist n y z:=by
  obtain ⟨r,hr,hlr⟩:=torusNatDist_spec n x y
  obtain ⟨s,hs,hls⟩:=torusNatDist_spec n y z
  have h:=torusNatDist_le n x z (r+s) (by rw [←torusShift_add,hr,hs])
  refine h.trans ?_
  rw [←hlr,←hls]
  exact_mod_cast (show (indexNatLength (r+s):ℝ)≤(indexNatLength r:ℝ)+(indexNatLength s:ℝ) by
    rw [indexNatLength_cast,indexNatLength_cast,indexNatLength_cast]
    exact indexLength_add_le r s)

def torusWeight (n:ℕ) [NeZero n] (a:ℝ) (x y:Site n):ℝ:=Real.exp (a*torusNatDist n x y)

theorem torusWeight_ge (n:ℕ) [NeZero n] (a:ℝ) (ha:0≤a) (x y:Site n):
    1≤torusWeight n a x y:=Real.one_le_exp (mul_nonneg ha (Nat.cast_nonneg _))

theorem torusWeight_path (n:ℕ) [NeZero n] (a:ℝ) (ha:0≤a) (x:Site n) (r s:Index):
    torusWeight n a x (torusShift n x (r+s))≤Real.exp (a*indexLength r)*Real.exp (a*indexLength s):=by
  unfold torusWeight
  rw [←Real.exp_add,←mul_add]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ ha
  have h:((torusNatDist n x (torusShift n x (r+s))):ℝ)≤ indexLength (r+s):=by
    rw [←indexNatLength_cast]
    exact_mod_cast torusNatDist_le n x (torusShift n x (r+s)) (r+s) rfl
  exact h.trans (indexLength_add_le r s)

theorem torusWeight_triangle (n:ℕ) [NeZero n] (a:ℝ) (ha:0≤a) (x y z:Site n):
    torusWeight n a x z≤torusWeight n a x y*torusWeight n a y z:=by
  unfold torusWeight
  rw [←Real.exp_add,←mul_add]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ ha
  exact_mod_cast torusNatDist_triangle n x y z

end
end XuGap.ActualNativeTorusWeight
#print axioms XuGap.ActualNativeTorusWeight.torusShift_zero
#print axioms XuGap.ActualNativeTorusWeight.torusShift_add
#print axioms XuGap.ActualNativeTorusWeight.indexLength_add_le
#print axioms XuGap.ActualNativeTorusWeight.indexNatLength_cast
#print axioms XuGap.ActualNativeTorusWeight.torusShift_onto
#print axioms XuGap.ActualNativeTorusWeight.torusNatDist_spec
#print axioms XuGap.ActualNativeTorusWeight.torusNatDist_le
#print axioms XuGap.ActualNativeTorusWeight.torusNatDist_triangle
#print axioms XuGap.ActualNativeTorusWeight.torusWeight_ge
#print axioms XuGap.ActualNativeTorusWeight.torusWeight_path
#print axioms XuGap.ActualNativeTorusWeight.torusWeight_triangle
