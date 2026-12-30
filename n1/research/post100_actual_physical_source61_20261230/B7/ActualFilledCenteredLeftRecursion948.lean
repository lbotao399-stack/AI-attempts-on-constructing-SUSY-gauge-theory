import XuGap.ActualFilledCenteredNative948
import Mathlib.Data.Nat.Choose.Basic

/-! The actual ordered left-source recursion before slot-order conversion.
The unpaired first source moves its odd row across all unmatched tail
sources; their number differs from the full tail length by an even number.
Paired first source uses the original inverse-contact minus sign. -/
noncomputable section
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.ActualFilledCenteredLeftRecursion948
open XuGap.ActualFilledCenteredNative948
variable {n : ℕ} [NeZero n]

def sourceSign (k : ℕ) : ℂ := (-1:ℂ)^(k.choose 2)

theorem sourceSign_succ (k : ℕ) : sourceSign (k+1) = (-1:ℂ)^k * sourceSign k := by
  rw [sourceSign,sourceSign,Nat.choose_succ_succ' k 1,Nat.choose_one_right,pow_add,mul_comm]

theorem sourceSign_add_two (k : ℕ) : sourceSign (k+2) = -sourceSign k := by
  rw [show k+2 = (k+1)+1 by omega,sourceSign_succ,sourceSign_succ,pow_succ]
  have h : (-1:ℂ)^k * (-1:ℂ)^k = 1 := by
    rw [←pow_add,show k+k = 2*k by omega,pow_mul]
    norm_num
  calc _ = -(((-1:ℂ)^k * (-1:ℂ)^k)*sourceSign k) := by ring
       _ = _ := by rw [h,one_mul]

def leftAux (J : NativeRow n → NativeRow n → ℂ) : ℕ → List (NativeRow n) → Obs n
  | 0,_ => 0
  | _+1,[] => 1
  | fuel+1,f::fs =>
    ((-1:ℂ)^fs.length) • (row f * leftAux J fuel fs) -
      ∑ j : Fin fs.length, ((-1:ℂ)^j.val * J f (fs.get j)) •
        leftAux J fuel (fs.eraseIdx j.val)

omit [NeZero n] in
theorem leftAux_eq_ordinary (J : NativeRow n → NativeRow n → ℂ)
    (fuel : ℕ) (fs : List (NativeRow n)) (h : fs.length < fuel) :
    leftAux J fuel fs = sourceSign fs.length • centeredAux J fuel fs := by
  induction fuel generalizing fs with
  | zero => omega
  | succ fuel ih =>
    cases fs with
    | nil => simp [leftAux,centeredAux,sourceSign]
    | cons f fs =>
      simp only [leftAux,centeredAux,List.length_cons,sub_eq_add_neg,smul_add,Finset.smul_sum]
      have hfs : fs.length < fuel := by simp at h; omega
      congr 1
      · rw [ih fs hfs,mul_smul_comm,smul_smul,sourceSign_succ]
      · rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j _
        have hj : (fs.eraseIdx j.val).length < fuel := lt_of_le_of_lt (List.length_eraseIdx_le fs j.val) hfs
        have hel : (fs.eraseIdx j.val).length + 2 = fs.length+1 := by
          have hp : 0 < fs.length := lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
          rw [List.length_eraseIdx,if_pos j.isLt]; omega
        rw [ih _ hj,smul_smul,← neg_smul,smul_smul,← hel,sourceSign_add_two]
        congr 1
        ring

def leftCentered (fs : List (NativeRow n)) : Obs n := leftAux fineContact (fs.length+1) fs

omit [NeZero n] in
theorem leftCentered_eq_ordinary (fs : List (NativeRow n)) :
    leftCentered fs = sourceSign fs.length • centered fs := by
  exact leftAux_eq_ordinary fineContact _ _ (Nat.lt_succ_self _)

#print axioms sourceSign_succ
#print axioms sourceSign_add_two
#print axioms leftAux_eq_ordinary
#print axioms leftCentered_eq_ordinary
end XuGap.ActualFilledCenteredLeftRecursion948
end
