import XuGap.FreeShifts

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# The free time derivative has trivial kernel for every positive even side
-/

open Matrix XuGap.ActualU1WilsonFrameU01
variable {n : ℕ} [NeZero n]

theorem one_turn (v : Slot n → ℂ) (x : Slice n) (f : Fiber) :
    ((freeShift n 0)^n *ᵥ v) ((0,x),f) = -v ((0,x),f) := by
  have hn := NeZero.ne n
  have h : n-1 < n := by omega
  have he : ((↑(n-1):Fin n).val + 1) = n := by
    rw [Fin.val_natCast,Nat.mod_eq_of_lt h]
    omega
  have hz : (↑(n-1):Fin n) + 1 = 0 := by
    rw [← Nat.cast_succ,show (n-1).succ = n by omega,Fin.natCast_self]
  rw [show (freeShift n 0)^n = (freeShift n 0)^(n-1) * freeShift n 0 by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)],← mulVec_mulVec,time_steps _ h,
    time_step,if_pos he,hz,neg_one_mul]

theorem ap_power (n : ℕ) [NeZero n] : (freeShift n 0)^n = -1 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  funext i
  obtain ⟨⟨a,x⟩,f⟩ := i
  have e (v : Slot n → ℂ) :
      ((freeShift n 0)^a.val *ᵥ v) ((0,x),f) = v ((a,x),f) := by
    rw [time_steps _ a.isLt,Fin.cast_val_eq_self]
  rw [neg_mulVec,one_mulVec,Pi.neg_apply,← e ((freeShift n 0)^n *ᵥ Pi.single j 1)]
  rw [mulVec_mulVec,← pow_add,add_comm,pow_add,← mulVec_mulVec,one_turn,e]

theorem square_invariant (v : Slot n → ℂ) (h : (freeShift n 0)^2 *ᵥ v = v) (r : ℕ) :
    (freeShift n 0)^(2*r) *ᵥ v = v := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ,pow_add,← mulVec_mulVec,h,ih]

theorem flat_diff_kernel (e : Even n) (v : Slot n → ℂ)
    (h : wilsonDiff 1 0 *ᵥ v = 0) : v = 0 := by
  rw [wilsonDiff,smul_mulVec_assoc,smul_eq_zero,sub_mulVec,sub_eq_zero] at h
  have hv := h.resolve_left (by norm_num)
  have h2 : (freeShift n 0)^2 *ᵥ v = v := by
    rw [freeShift,pow_two,← mulVec_mulVec,hv,mulVec_mulVec,actual_shift_unitaryR,one_mulVec]
  obtain ⟨r,hr⟩ := e
  have hh := square_invariant v h2 r
  rw [two_mul,← hr,ap_power,neg_mulVec,one_mulVec] at hh
  funext i
  have t : -(v i) = v i := congrFun hh i
  change v i = 0
  have q : (2:ℂ) * v i = 0 := by rw [two_mul,← neg_eq_iff_add_eq_zero, t]
  exact (mul_eq_zero.mp q).resolve_left (by norm_num)

#print axioms XuGap.OriginalMeasure.one_turn
#print axioms XuGap.OriginalMeasure.ap_power
#print axioms XuGap.OriginalMeasure.square_invariant
#print axioms XuGap.OriginalMeasure.flat_diff_kernel

end XuGap.OriginalMeasure
