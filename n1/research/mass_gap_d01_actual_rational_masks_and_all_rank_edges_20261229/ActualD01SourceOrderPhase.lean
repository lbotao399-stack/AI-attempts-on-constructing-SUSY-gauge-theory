import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
namespace XuGap.ActualD01SourceOrderPhase
/-- Original left-source order: η_i moves across i−1 previous odd fields.
This is the sign in ActualFiniteSU2OverlapU01.leftSourceCoefficient;
the direct original degree2/4 exterior check is separately archived. -/
def sourceExponent (k:ℕ):ℕ:=k*(k-1)/2
def sourcePhase (k:ℕ):ℂ:=(-1:ℂ)^(sourceExponent k)
theorem source_exponent_add_two (k:ℕ):sourceExponent (k+2)=sourceExponent k+2*k+1 := by
  cases k with
  | zero => norm_num [sourceExponent]
  | succ k =>
    unfold sourceExponent
    rw [show k+1+2-1=k+1+1 by omega,show k+1-1=k by omega]
    rw [show (k+1+2)*(k+1+1)=(k+1)*k+2*(2*(k+1)+1) by ring,
      Nat.add_mul_div_left _ _ (by decide:0<2)]
    omega
theorem source_phase_two : sourcePhase 2=-1 := by norm_num [sourcePhase,sourceExponent]
theorem source_phase_four : sourcePhase 4=1 := by norm_num [sourcePhase,sourceExponent]
/-- Each complete pair deletion changes the source/field phase by exactly −1. -/
theorem source_phase_add_two (k:ℕ):sourcePhase (k+2)= -sourcePhase k := by
  unfold sourcePhase
  rw [source_exponent_add_two,pow_add,pow_add,pow_mul]
  norm_num
theorem source_phase_even (j:ℕ):sourcePhase (2*j)=(-1:ℂ)^j := by
  induction j with
  | zero => norm_num [sourcePhase,sourceExponent]
  | succ j ih =>
    rw [show 2*(j+1)=2*j+2 by omega,source_phase_add_two,pow_succ,ih]
    ring
#print axioms source_exponent_add_two
#print axioms source_phase_two
#print axioms source_phase_four
#print axioms source_phase_add_two
#print axioms source_phase_even
end XuGap.ActualD01SourceOrderPhase
