import XuGap.NativeDonorColorCocycle947
import XuGap.NativeActualReflectedBackLink947
import XuGap.ActualNativeFlatTwist
namespace XuGap.NativeActualWordBackCancellation947
noncomputable section
open XuGap.NativeDonorColorCocycle947 XuGap.NativeDonorColorReality947 XuGap.NativeDonorColorBridge947
open XuGap.NativeActualReflectedBackLink947 XuGap.NativeReflectedPeriodizedEdge947
open XuGap.NativeReflectedDeck947 XuGap.NativeReflectedGrid947
open XuGap.NativePTransitions947 XuGap.NativeSmoothBandRealDenom947
open XuGap.ActualNativeFlatTwist XuGap.ActualNativeTorusWeight
open XuGap.ActualMagneticSignedPaths XuGap.ActualMagneticPathTransport

theorem reduce_shift_step (n:ℕ) [NeZero n] (x:Grid n) (r:Alias):
    reduce (representative x+r)=torusShift n x r:=by
  funext i
  change ((((x i).val:ℤ)+r i:ℤ):ZMod n)=x i+(r i:ZMod n)
  push_cast
  rw [ZMod.natCast_zmod_val]

theorem deck_shift_add (n:ℕ) [NeZero n] (x:Grid n) (r s:Alias):
    deck n (representative x+(r+s))=
      deck n (representative x+r)+deck n (representative (torusShift n x r)+s):=by
  funext i
  exact axisWrap_add n i x r s

theorem deck_shift_reverse (n:ℕ) [NeZero n] (x:Grid n) (r:Alias):
    deck n (representative (torusShift n x r)+(-r))= -(deck n (representative x+r)):=by
  have h:=deck_shift_add n x r (-r)
  rw [add_neg_cancel,add_zero,deck_representative_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem signed_step_opposite (a:Step):stepVector (opposite a)= -stepVector a:=
  eq_neg_of_add_eq_zero_left (by rw [add_comm];exact stepVector_opposite a)

theorem lifted_back_cancel (n:ℕ) (eps:ℝ) (base:Vec→U) (z:Alias) (a:Step):
    backLift n eps base z a*backLift n eps base (z+stepVector a) (opposite a)=1:=by
  rcases a with ⟨i,b⟩
  cases b
  · have hv:stepVector (i,false)= -pstep i:=by
      have h:=signed_step_opposite (i,true)
      exact h
    simp only [backLift,opposite,Bool.not_false,Bool.false_eq_true,if_false,if_true,hv]
    rw [show z+(-pstep i)=z-pstep i by abel,mul_inv_cancel]
  · change (forwardLift n eps base z i)⁻¹*
      forwardLift n eps base (z+stepVector (i,true)-pstep i) i=1
    rw [show stepVector (i,true)=pstep i by rfl,add_sub_cancel_right,inv_mul_cancel]

theorem donorAd_gamma_reverse_units (k:Shift):
    donorAdHom (gamma (-k))=(donorAdHom (gamma k))⁻¹:=by
  have h:donorAdHom (gamma k)*donorAdHom (gamma (-k))=1:=Units.ext (donorAd_gamma_reverse k)
  exact eq_inv_of_mul_eq_one_right h

/-- Exact cancellation of actual original twisted finite back edges
in physical adjoint coordinates. Lifted path and deck central sign
are not discarded; the actual donor adjoint maps the sign to one. -/
theorem actual_word_back_cancel (n:ℕ) [NeZero n] (eps:ℝ) (base:Vec→U) (x:Grid n) (a:Step):
    donorAd (periodizedBackLink n (backLift n eps base) x a)*
      donorAd (periodizedBackLink n (backLift n eps base) (torusShift n x (stepVector a)) (opposite a))=1:=by
  let z:=representative x
  let r:=stepVector a
  let y:=torusShift n x r
  let k:=deck n (z+r)
  have hz:z+r=representative y+(n:ℤ) • k:=by
    have h:=lifted_decomposition n (z+r)
    rw [reduce_shift_step] at h
    exact h
  have htw:backLift n eps base (z+r) (opposite a)=
    gamma k*backLift n eps base (representative y) (opposite a)*(gamma k)⁻¹:=by
    rw [hz,backLift_twist]
  have hk:deck n (representative y+stepVector (opposite a))= -k:=by
    rw [signed_step_opposite]
    exact deck_shift_reverse n x r
  have hback:donorAdHom (backLift n eps base z a)*
      donorAdHom (backLift n eps base (z+r) (opposite a))=1:=by
    rw [←map_mul,lifted_back_cancel,map_one]
  have ht:donorAdHom (backLift n eps base (z+r) (opposite a))=
      donorAdHom (gamma k)*donorAdHom (backLift n eps base (representative y) (opposite a))*
        (donorAdHom (gamma k))⁻¹:=by rw [htw,map_mul,map_mul,map_inv]
  have H:donorAdHom (periodizedBackLink n (backLift n eps base) x a)*
      donorAdHom (periodizedBackLink n (backLift n eps base) y (opposite a))=1:=by
    change donorAdHom (backLift n eps base z a*gamma k)*
      donorAdHom (backLift n eps base (representative y) (opposite a)*
        gamma (deck n (representative y+stepVector (opposite a))))=1
    rw [hk,map_mul,map_mul,donorAd_gamma_reverse_units]
    rw [mul_assoc (donorAdHom (backLift n eps base z a))]
    rw [←mul_assoc (donorAdHom (gamma k)),←ht]
    exact hback
  exact congrArg (fun u:COpˣ=>(u:COp)) H

end
end XuGap.NativeActualWordBackCancellation947
#print axioms XuGap.NativeActualWordBackCancellation947.reduce_shift_step
#print axioms XuGap.NativeActualWordBackCancellation947.deck_shift_add
#print axioms XuGap.NativeActualWordBackCancellation947.deck_shift_reverse
#print axioms XuGap.NativeActualWordBackCancellation947.signed_step_opposite
#print axioms XuGap.NativeActualWordBackCancellation947.lifted_back_cancel
#print axioms XuGap.NativeActualWordBackCancellation947.donorAd_gamma_reverse_units
#print axioms XuGap.NativeActualWordBackCancellation947.actual_word_back_cancel
