import XuGap.ActualU2GaugeMass
import Mathlib.Tactic.FinCases
import Mathlib.Data.Nat.ModEq
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
namespace XuGap.ActualU2APShiftPower
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
open ActualFiniteSU2OverlapU01 ActualU1WilsonFrameU01 ActualU1BlockShiftU01 ActualU1AdjointAlgebraU01 ActualU2GaugeMass
variable {n:ℕ} [NeZero n]

def advanceN (x:Site n) (μ:Fin 4) (k:ℕ) : Site n :=
  (if μ=0 then x.1+(k:Fin n) else x.1,
   if μ=1 then x.2.1+(k:Fin n) else x.2.1,
   if μ=2 then x.2.2.1+(k:Fin n) else x.2.2.1,
   if μ=3 then x.2.2.2+(k:Fin n) else x.2.2.2)

theorem advancePow (x:Site n) (μ:Fin 4) (k:ℕ) : ((advancePerm μ)^k) x=advanceN x μ k := by
  induction k with
  | zero => simp [advanceN]
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih]
    fin_cases μ <;> simp [advancePerm,advance,advanceN,Nat.cast_succ,add_assoc]

theorem coord_advancePow (x:Site n) (μ:Fin 4) (k:ℕ) :
    (coord (((advancePerm μ)^k) x) μ).val=((coord x μ).val+k)%n := by
  rw [advancePow]
  fin_cases μ <;> simp [advanceN,coord,Fin.val_add,Fin.val_natCast,Nat.add_mod_mod]

theorem advancePow_n (μ:Fin 4) : (advancePerm (n:=n) μ)^n=1 := by
  apply Equiv.ext
  intro x
  rw [advancePow]
  fin_cases μ <;> simp [advanceN]

def apPhase (x:Site n) (μ:Fin 4) (k:ℕ) : ℂ := (-1:ℂ)^(((coord x μ).val+k)/n)

theorem apPhase_zero (x:Site n) (μ:Fin 4) : apPhase x μ 0=1 := by
  unfold apPhase
  rw [Nat.add_zero,Nat.div_eq_of_lt (coord x μ).isLt,pow_zero]

theorem apPhase_step (hn:1<n) (x:Site n) (μ:Fin 4) (k:ℕ) :
    apPhase x μ (k+1)=apPhase x μ k*spinSeam (((advancePerm μ)^k) x) μ := by
  unfold apPhase spinSeam
  rw [coord_advancePow,←Nat.add_assoc,Nat.add_div (by omega : 0<n),Nat.div_eq_of_lt hn,
    Nat.mod_eq_of_lt hn,add_zero]
  have hh : ((coord x μ).val+k)%n<n := Nat.mod_lt _ (by omega)
  by_cases h:((coord x μ).val+k)%n+1=n
  · rw [if_pos h,if_pos (by omega : n≤((coord x μ).val+k)%n+1),pow_succ]
  · rw [if_neg h,if_neg (by omega : ¬n≤((coord x μ).val+k)%n+1),add_zero,mul_one]

theorem apPhase_n (x:Site n) (μ:Fin 4) : apPhase x μ n= -1 := by
  unfold apPhase
  rw [Nat.add_div_right _ (Nat.pos_of_ne_zero (NeZero.ne n)),Nat.div_eq_of_lt (coord x μ).isLt,zero_add,pow_one]

theorem identity_shift_block (μ:Fin 4) : shift (identityConfig n) μ=
    blockShift (advancePerm μ) (fun x=>spinSeam x μ • (1:FiberM)) := by
  rw [shift_block]
  apply congrArg (blockShift (advancePerm (n:=n) μ))
  funext x
  change shiftFiber (identityConfig n) μ x = spinSeam x μ • (1:FiberM)
  unfold shiftFiber identityConfig
  rw [adjoint_one,fiberColor_one]

theorem identity_shift_pow (hn:1<n) (μ:Fin 4) (k:ℕ) :
    (shift (identityConfig n) μ)^k =
      blockShift ((advancePerm μ)^k) (fun x=>apPhase x μ k • (1:FiberM)) := by
  induction k with
  | zero => simp only [pow_zero,apPhase_zero,one_smul]; exact (blockShift_one (P:=Site n) (F:=Fin 4×Fin 3)).symm
  | succ k ih =>
    rw [pow_succ,ih,identity_shift_block,blockShift_mul]
    have hp : ((advancePerm (n:=n) μ)^k).trans (advancePerm μ)=(advancePerm μ)^(k+1) := by
      rw [pow_succ']
      rfl
    rw [hp]
    apply congrArg (blockShift ((advancePerm (n:=n) μ)^(k+1)))
    funext x
    rw [apPhase_step hn]
    simp [smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm]

theorem identity_shift_ap_power (hn:1<n) (μ:Fin 4) : (shift (identityConfig n) μ)^n= -1 := by
  rw [identity_shift_pow hn,advancePow_n]
  simp only [apPhase_n,neg_smul,one_smul]
  ext i j
  by_cases h:i.1=j.1 <;> simp [blockShift,Matrix.one_apply,h,Prod.ext_iff,eq_comm]

#print axioms advancePow
#print axioms coord_advancePow
#print axioms advancePow_n
#print axioms apPhase_zero
#print axioms apPhase_step
#print axioms apPhase_n
#print axioms identity_shift_block
#print axioms identity_shift_pow
#print axioms identity_shift_ap_power
end
end XuGap.ActualU2APShiftPower
