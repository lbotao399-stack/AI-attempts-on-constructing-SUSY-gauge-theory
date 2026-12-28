import XuGap.ActualNativeTorusWeight
import XuGap.ActualNativeOrderedTransport
namespace XuGap.ActualNativeFlatTwist
noncomputable section
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights XuGap.ActualMagneticSignedPaths

/-- Literal integer deck winding along the selected original spin
structure axis, based on the actual finite site representative. -/
def axisWrap (n:ℕ) (i:Fin 4) (x:ActualNativeTorusWeight.Site n) (r:Index):ℤ:=
  (((x i).val:ℤ)+r i)/(n:ℤ)

theorem axisWrap_decomposition (n:ℕ) [NeZero n] (i:Fin 4)
    (x:ActualNativeTorusWeight.Site n) (r:Index):
    ((x i).val:ℤ)+r i=((torusShift n x r i).val:ℤ)+(n:ℤ)*axisWrap n i x r:=by
  have h:((((x i).val:ℤ)+r i:ℤ):ZMod n)=torusShift n x r i:=by
    push_cast
    simp [torusShift,ZMod.natCast_zmod_val]
  rw [←h,ZMod.val_intCast]
  exact (Int.emod_add_ediv (((x i).val:ℤ)+r i) (n:ℤ)).symm

theorem axisWrap_zero (n:ℕ) [NeZero n] (i:Fin 4) (x:ActualNativeTorusWeight.Site n):
    axisWrap n i x 0=0:=by
  unfold axisWrap
  simp only [Pi.zero_apply,add_zero]
  exact Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast (x i).val_lt)

theorem axisWrap_add (n:ℕ) [NeZero n] (i:Fin 4)
    (x:ActualNativeTorusWeight.Site n) (r s:Index):
    axisWrap n i x (r+s)=axisWrap n i x r+axisWrap n i (torusShift n x r) s:=by
  have h:=axisWrap_decomposition n i x r
  change (((x i).val:ℤ)+(r+s) i)/(n:ℤ)=
    axisWrap n i x r+axisWrap n i (torusShift n x r) s
  rw [Pi.add_apply,←add_assoc,h]
  rw [show ((torusShift n x r i).val:ℤ)+(n:ℤ)*axisWrap n i x r+s i=
    (((torusShift n x r i).val:ℤ)+s i)+axisWrap n i x r*(n:ℤ) by ring]
  rw [Int.add_mul_ediv_right _ _ (by exact_mod_cast NeZero.ne n)]
  change axisWrap n i (torusShift n x r) s+axisWrap n i x r=_
  exact add_comm _ _

def twistFactor (n:ℕ) (i:Fin 4) (ζ:ℂ) (x:ActualNativeTorusWeight.Site n) (r:Index):ℂ:=
  ζ ^ axisWrap n i x r

theorem twistFactor_zero (n:ℕ) [NeZero n] (i:Fin 4) (ζ:ℂ) (x:ActualNativeTorusWeight.Site n):
    twistFactor n i ζ x 0=1:=by simp [twistFactor,axisWrap_zero]

theorem twistFactor_add (n:ℕ) [NeZero n] (i:Fin 4) (ζ:ℂ) (hζ:ζ≠0)
    (x:ActualNativeTorusWeight.Site n) (r s:Index):
    twistFactor n i ζ x (r+s)=twistFactor n i ζ x r*twistFactor n i ζ (torusShift n x r) s:=by
  rw [twistFactor,axisWrap_add,zpow_add₀ hζ]
  rfl

theorem twistFactor_norm (n:ℕ) (i:Fin 4) (ζ:ℂ) (hζ:‖ζ‖=1)
    (x:ActualNativeTorusWeight.Site n) (r:Index):‖twistFactor n i ζ x r‖=1:=by
  rw [twistFactor,norm_zpow,hζ,one_zpow]

theorem twistFactor_reverse (n:ℕ) [NeZero n] (i:Fin 4) (ζ:ℂ) (hζ:ζ≠0)
    (x:ActualNativeTorusWeight.Site n) (r:Index):
    twistFactor n i ζ x r*twistFactor n i ζ (torusShift n x r) (-r)=1:=by
  rw [←twistFactor_add _ _ _ hζ,add_neg_cancel,twistFactor_zero]

theorem twistFactor_star (n:ℕ) [NeZero n] (i:Fin 4) (ζ:ℂ) (hζ:ζ≠0) (hs:star ζ=ζ⁻¹)
    (x:ActualNativeTorusWeight.Site n) (r:Index):
    star (twistFactor n i ζ x r)=twistFactor n i ζ (torusShift n x r) (-r):=by
  have h:=twistFactor_reverse n i ζ hζ x r
  have hr:star (twistFactor n i ζ x r)=(twistFactor n i ζ x r)⁻¹:=by
    unfold twistFactor
    rw [star_zpow₀,hs,inv_zpow]
  rw [hr]
  have hz:twistFactor n i ζ x r≠0:=zpow_ne_zero _ hζ
  apply mul_left_cancel₀ hz
  rw [mul_inv_cancel₀ hz,h]

theorem twistFactor_real (n:ℕ) (i:Fin 4) (ζ:ℂ) (hζ:star ζ=ζ)
    (x:ActualNativeTorusWeight.Site n) (r:Index):
    star (twistFactor n i ζ x r)=twistFactor n i ζ x r:=by
  simp [twistFactor,star_zpow₀,hζ]

end
end XuGap.ActualNativeFlatTwist
#print axioms XuGap.ActualNativeFlatTwist.axisWrap_decomposition
#print axioms XuGap.ActualNativeFlatTwist.axisWrap_zero
#print axioms XuGap.ActualNativeFlatTwist.axisWrap_add
#print axioms XuGap.ActualNativeFlatTwist.twistFactor_zero
#print axioms XuGap.ActualNativeFlatTwist.twistFactor_add
#print axioms XuGap.ActualNativeFlatTwist.twistFactor_norm
#print axioms XuGap.ActualNativeFlatTwist.twistFactor_reverse
#print axioms XuGap.ActualNativeFlatTwist.twistFactor_star
#print axioms XuGap.ActualNativeFlatTwist.twistFactor_real
