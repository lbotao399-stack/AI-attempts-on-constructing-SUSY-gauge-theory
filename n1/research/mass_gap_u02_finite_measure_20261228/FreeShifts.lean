import XuGap.RealPolarity

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Literal flat shifts with the antiperiodic seam
-/

open Matrix XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualU1WilsonFrameU01

variable {n : ℕ} [NeZero n]

def freeShift (n : ℕ) [NeZero n] (μ : Fin 4) : Op n := shift 1 μ

theorem flat_entry (μ : Fin 4) (i j : Slot n) :
    freeShift n μ i j = if j = (advance i.1 μ,i.2) then spinSeam i.1 μ else 0 := by
  have h : (adjColor 1 i.2.2 j.2.2 : ℂ) = if i.2.2 = j.2.2 then 1 else 0 := by
    change adMatrix 1 _ _ = _
    rw [adjoint_one,Matrix.one_apply]
  have eqv : j = (advance i.1 μ,i.2) ↔
      (j.1 = advance i.1 μ ∧ i.2.1 = j.2.1) ∧ i.2.2 = j.2.2 := by
    constructor
    · rintro rfl; exact ⟨⟨rfl,rfl⟩,rfl⟩
    · rintro ⟨⟨a,b⟩,c⟩
      exact Prod.ext a (Prod.ext b.symm c.symm)
  simp only [freeShift,shift,Pi.one_apply,h,eqv,mul_ite,mul_one,mul_zero]
  split_ifs <;> first | rfl | tauto

theorem flat_shift (μ : Fin 4) (v : Slot n → ℂ) (i : Slot n) :
    (freeShift n μ *ᵥ v) i = spinSeam i.1 μ * v (advance i.1 μ,i.2) := by
  simp [Matrix.mulVec,dotProduct,flat_entry,ite_mul]

theorem flat_commute (μ ν : Fin 4) : Commute (freeShift n μ) (freeShift n ν) := by
  by_cases h : μ = ν
  · subst ν; exact Commute.refl _
  apply Matrix.ext_of_mulVec_single
  intro j
  funext i
  rw [← mulVec_mulVec,← mulVec_mulVec]
  simp only [flat_shift,seam_other _ μ ν h,seam_other _ ν μ (Ne.symm h)]
  rw [advance_comm i.1 μ ν]
  ring

abbrev Slice (n : ℕ) := Fin n × Fin n × Fin n
abbrev Fiber := Fin 4 × Fin 3

theorem time_step (v : Slot n → ℂ) (a : Fin n) (x : Slice n) (f : Fiber) :
    (freeShift n 0 *ᵥ v) ((a,x),f) =
      (if a.val+1 = n then -1 else 1) * v ((a+1,x),f) := by
  rw [flat_shift]
  simp [advance,spinSeam,coord]

theorem time_steps (k : ℕ) (hk : k < n) (v : Slot n → ℂ) (x : Slice n) (f : Fiber) :
    ((freeShift n 0)^k *ᵥ v) ((0,x),f) = v (((k:Fin n),x),f) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    have h : ((k:Fin n).val+1) ≠ n := by
      rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
      omega
    rw [pow_succ,← mulVec_mulVec,ih (by omega),time_step,if_neg h,one_mul,Nat.cast_succ]

#print axioms XuGap.OriginalMeasure.flat_entry
#print axioms XuGap.OriginalMeasure.flat_shift
#print axioms XuGap.OriginalMeasure.flat_commute
#print axioms XuGap.OriginalMeasure.time_step
#print axioms XuGap.OriginalMeasure.time_steps

end XuGap.OriginalMeasure
