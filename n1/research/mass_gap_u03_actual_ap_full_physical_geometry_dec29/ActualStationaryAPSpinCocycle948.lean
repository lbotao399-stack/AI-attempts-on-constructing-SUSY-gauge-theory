import XuGap.ActualNativeTorusWeight
import Mathlib.Tactic

/-! Actual spin character of antiperiodic lattice lift. The relative
AP phase depends on the true integer winding at the actual initial
site, and is multiplicative under ordered path concatenation.
Spin signs do not add curvature or alter loop comparison costs. -/
noncomputable section
namespace XuGap.ActualStationaryAPSpinCocycle948
open scoped BigOperators
open XuGap.ActualNativeHaarWeights XuGap.ActualNativeTorusWeight
variable {n:ℕ} [NeZero n]

def wind (x:Site n) (r:Index) (i:Fin 4):ℤ:=
  ((x i).val+r i-(torusShift n x r i).val)/(n:ℤ)

theorem wind_num (x:Site n) (r:Index) (i:Fin 4):
    (n:ℤ)*wind x r i=(x i).val+r i-(torusShift n x r i).val:=by
  unfold wind
  rw [mul_comm]
  apply Int.ediv_mul_cancel
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp
  simp only [Int.cast_sub,Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val,torusShift,sub_self]

theorem wind_add (x:Site n) (r s:Index) (i:Fin 4):
    wind x (r+s) i=wind x r i+wind (torusShift n x r) s i:=by
  have hn:(n:ℤ)≠0:=by exact_mod_cast NeZero.ne n
  apply mul_left_cancel₀ hn
  rw [mul_add,wind_num,wind_num,wind_num,torusShift_add]
  simp [Pi.add_apply]
  ring

theorem wind_zero (x:Site n) (i:Fin 4):wind x 0 i=0:=by
  simp [wind,torusShift_zero]

def windingSum (ap:Fin 4→Bool) (x:Site n) (r:Index):ℤ:=
  ∑ i,if ap i then wind x r i else 0

def apSign (ap:Fin 4→Bool) (x:Site n) (r:Index):ℂ:=(-1:ℂ)^windingSum ap x r

theorem windingSum_add (ap:Fin 4→Bool) (x:Site n) (r s:Index):
    windingSum ap x (r+s)=windingSum ap x r+windingSum ap (torusShift n x r) s:=by
  unfold windingSum
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h:ap i=true <;> simp [h,wind_add]

theorem apSign_add (ap:Fin 4→Bool) (x:Site n) (r s:Index):
    apSign ap x (r+s)=apSign ap x r*apSign ap (torusShift n x r) s:=by
  rw [apSign,windingSum_add,zpow_add₀ (by norm_num:(-1:ℂ)≠0)]
  rfl

theorem apSign_zero (ap:Fin 4→Bool) (x:Site n):apSign ap x 0=1:=by
  simp [apSign,windingSum,wind_zero]

omit [NeZero n] in theorem apSign_norm (ap:Fin 4→Bool) (x:Site n) (r:Index):‖apSign ap x r‖=1:=by
  simp [apSign,norm_zpow]

theorem apSign_reverse (ap:Fin 4→Bool) (x:Site n) (r:Index):
    apSign ap x r*apSign ap (torusShift n x r) (-r)=1:=by
  rw [←apSign_add,add_neg_cancel,apSign_zero]

end XuGap.ActualStationaryAPSpinCocycle948
end
#print axioms XuGap.ActualStationaryAPSpinCocycle948.wind_num
#print axioms XuGap.ActualStationaryAPSpinCocycle948.wind_add
#print axioms XuGap.ActualStationaryAPSpinCocycle948.apSign_add
#print axioms XuGap.ActualStationaryAPSpinCocycle948.apSign_norm
#print axioms XuGap.ActualStationaryAPSpinCocycle948.apSign_reverse
