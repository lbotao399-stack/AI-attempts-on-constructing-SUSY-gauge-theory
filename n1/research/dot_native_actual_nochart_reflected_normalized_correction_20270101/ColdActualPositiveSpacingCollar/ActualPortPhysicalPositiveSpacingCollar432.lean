import ActualPortDoubledNativeNode432
import ActualPortEmuDressedOriginalPositive432
import Mathlib.Data.ZMod.ValMinAbs
/-! Actual physical positive-time support implies the literal doubled
native node collar once the positive time bound has a three-fine-step
margin from the antipodal time plane. No lattice limit is asserted. -/
namespace Paper
open YM YM.Lattice
noncomputable section
set_option maxHeartbeats 300000
theorem actualPortPhysicalPositiveSpacingCollar432 (N:ℕ+) (a T:ℝ)
    (ha:0<a) (hcap:2*T+3*a<a*N.val) (x:Site N) (i:Axis)
    (hx:0<(x i).valMinAbs) (ht:a*(x i).valMinAbs≤T) :
    0<((YM.CF.Cube.node x) i).val ∧
      ((YM.CF.Cube.node x) i).val+2<N.val :=by
  have hn:2*(x i).val+1<(N*2:ℕ+).val:=by
    change 2*(x i).val+1<N.val*2
    have := ZMod.val_lt (x i)
    omega
  rw [actualPortDoubledNativeNode432, ZMod.val_natCast_of_lt hn]
  have hv:(x i).val≤N.val/2:= ((x i).valMinAbs_nonneg_iff).mp hx.le
  rw [ZMod.valMinAbs_def_pos,if_pos hv] at ht
  push_cast at ht
  have hreal : ((2*(x i).val+3:ℕ):ℝ)<N.val:=by
    push_cast
    apply (mul_lt_mul_iff_right₀ ha).mp
    linarith only [hcap,ht]
  exact ⟨by omega,by exact_mod_cast hreal⟩
end
end Paper
#print axioms Paper.actualPortPhysicalPositiveSpacingCollar432
