import ActualBufferedBand432
import ActualPortDoubledNativeNode432
/-! Literal physical centered coordinate on actual matter sites.
A positive physical compact half-collar gives enough original
gauge band buffer, simultaneously at the zero and opposite
planes, once a(w+5) is small. No seam-row rounding shortcut. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Buffered Finset
noncomputable section
set_option maxHeartbeats 850000
theorem actualPortBufferedCompactCollarNode432(N:Side)(a ε:ℝ)(ha:0<a)(hε:0<ε)(w:ℕ)
    (hroom:a*(w+5:ℕ)≤2*ε)(x:Site N)
    (hleft:-(a*N.val)/2+ε<a*(x 3).valMinAbs)
    (hright:a*(x 3).valMinAbs< -ε):
    node x∈band N 3 (N.val:ℤ) (w+4):=by
  have hneg:(x 3).valMinAbs<0:=by
    have he:((x 3).valMinAbs:ℝ)<0:=by
      by_contra! h
      have hp:=mul_nonneg ha.le h
      linarith
    exact_mod_cast he
  have hhalf:N.val/2<(x 3).val:=by
    by_contra! h
    exact (not_lt_of_ge ((x 3).valMinAbs_nonneg_iff.mpr h)) hneg
  have hm:(x 3).valMinAbs=(x 3).val-(N.val:ℤ):=by
    rw [ZMod.valMinAbs_def_pos,if_neg (not_le.mpr hhalf)]
  rw [hm] at hleft hright
  push_cast at hleft hright hroom
  have hl: (N.val:ℝ)+(w+4:ℕ)≤2*(x 3).val+1:=by
    by_contra! h
    have hp:=mul_pos ha (sub_pos.mpr h)
    push_cast at hp
    nlinarith
  have hr: (2*(x 3).val+1:ℝ)+(w+4:ℕ)≤2*N.val:=by
    by_contra! h
    have hp:=mul_pos ha (sub_pos.mpr h)
    push_cast at hp
    nlinarith
  have hln:N.val+(w+4)≤2*(x 3).val+1:=by exact_mod_cast hl
  have hrn:(2*(x 3).val+1)+(w+4)≤2*N.val:=by exact_mod_cast hr
  let r:=2*(x 3).val+1-N.val
  have hnode:((node x) 3-(N.val:ℤ):ZMod (More N).val)=(r:ZMod (More N).val):=by
    rw [actualPortDoubledNativeNode432]
    change ((2*(x 3).val+1:ℕ):ZMod (More N).val)-(N.val:ℤ)=(r:ZMod (More N).val)
    have hs:r+N.val=2*(x 3).val+1:=by unfold r;omega
    have hz:=congrArg (fun k:ℕ=>(k:ZMod (More N).val)) hs
    rw [Nat.cast_add] at hz
    rw [←hz,Int.cast_natCast,add_sub_cancel_right]
  have hrl:r<(More N).val:=by
    change r<N.val*2
    unfold r
    omega
  apply (band_spec 3 (N.val:ℤ) (w+4) _).mpr
  rw [hnode,ZMod.val_natCast_of_lt hrl]
  unfold r
  omega
end
end Paper
#print axioms Paper.actualPortBufferedCompactCollarNode432
