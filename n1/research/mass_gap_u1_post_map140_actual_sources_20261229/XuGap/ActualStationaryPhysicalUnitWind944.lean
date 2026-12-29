import XuGap.ActualStationaryAPOriginalSite948
import XuGap.ActualStationaryNativeFundamentalDeckWord944

/-! The literal fundamental positive-edge seam wind is the integer
cover winding of one physical coordinate step, before native spin
reflection. Original actual side n≥2. -/
namespace XuGap.ActualStationaryPhysicalUnitWind944
open XuGap.MagneticGrid
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualNativeTorusWeight (torusShift)
open XuGap.ActualStationaryAPOriginalSite948
open XuGap.ActualFiniteSU2OverlapU01 (Site coord)
local notation "TSite" => XuGap.ActualNativeTorusWeight.Site
local notation "AWind" => XuGap.ActualStationaryAPSpinCocycle948.wind
noncomputable section
variable {n:ℕ} [NeZero n]

theorem unitWind_eq (hn:2≤n) (x:TSite n) (i:Fin 4):
    AWind x (Pi.single i (1:ℤ))=
      if (x i).val+1=n then Pi.single i (1:ℤ) else 0:=by
  have hn0:(n:ℤ)≠0:=by exact_mod_cast NeZero.ne n
  have hval: (1:ZMod n).val=1:=ZMod.val_one'' (by omega)
  funext j
  apply mul_left_cancel₀ hn0
  rw [XuGap.ActualStationaryAPSpinCocycle948.wind_num]
  by_cases hj:j=i
  · subst j
    simp only [torusShift,Pi.single_eq_same,Int.cast_one,ZMod.val_add,hval]
    have hlt: (x i).val<n:=ZMod.val_lt _
    by_cases hw:(x i).val+1=n
    · simp only [hw,Nat.mod_self,if_true,Pi.single_eq_same,mul_one,Int.ofNat_zero,sub_zero]
      omega
    · have hl:(x i).val+1<n:=by omega
      simp only [hw,if_false,Pi.zero_apply,mul_zero,Nat.mod_eq_of_lt hl]
      omega
  · have hz:(Pi.single i (1:ℤ):Index) j=0:=by simp [Pi.single_apply,hj]
    simp only [torusShift,hz,Int.cast_zero,add_zero,sub_self]
    split <;> simp [Pi.single_apply,hj]

theorem originalSite_coordVal (x:Site n) (i:Fin 4):
    ((originalSite x) i).val=(coord x i).val:=by
  cases n with
  | zero=>exact Fin.elim0 x.1
  | succ n=>
    rw [originalSite_literal]
    fin_cases i <;> rfl

theorem actualPositiveWind (hn:2≤n) (x:Site n) (i:Fin 4):
    AWind (originalSite x) (Pi.single i (1:ℤ))=wind x i:=by
  rw [unitWind_eq hn,originalSite_coordVal]
  rfl

end
end XuGap.ActualStationaryPhysicalUnitWind944
#print axioms XuGap.ActualStationaryPhysicalUnitWind944.unitWind_eq
#print axioms XuGap.ActualStationaryPhysicalUnitWind944.actualPositiveWind
