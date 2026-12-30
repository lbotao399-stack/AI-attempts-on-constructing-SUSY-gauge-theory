import XuGap.WardTaperNative
import XuGap.WardImbalanceWeight

/-!
# The literal paired slots of the original Majorana polynomial
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied XuGap.ActualU1SourceWellDefinedU01
open XuGap.WardImbalance
namespace XuGap.WardTaper

variable {n : ℕ}

def paired (a : Slot n → ℝ) :=
  ∀ (i j : Slot n), charge i j ≠ 0 → a i = a j

def channels (p m : Site n → Fin 3 → ℝ) (i : Slot n) :=
  if i.2.1.val < 2 then p i.1 i.2.2 else m i.1 i.2.2

theorem paired_channels (p m : Site n → Fin 3 → ℝ) : paired (channels p m) := by
  rintro ⟨x,i,c⟩ ⟨y,j,d⟩
  simp only [charge,liftSpin,channels,charge_entries]
  by_cases h : x=y ∧ c=d
  · obtain ⟨rfl,rfl⟩ := h
    fin_cases i <;> fin_cases j <;> norm_num
  · simp [h]

theorem paired_advance {a h : Slot n → ℝ} (ha : paired a) (hh : paired h) :
    paired (advance a h) := by
  intro i j hij
  rw [advance,advance,ha i j hij,hh i j hij]

theorem paired_diag {a : Slot n → ℝ} (ha : paired a) :
    (diag a)ᵀ * charge = charge * diag a := by
  ext i j
  rw [diag,Matrix.diagonal_transpose,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases h : charge i j = 0
  · rw [h,zero_mul,mul_zero]
  · rw [ha i j h,mul_comm]

theorem half_diag (a : Slot n → ℝ) : half n * diag a = diag a * half n := by
  ext ⟨x,i,c⟩ ⟨y,j,d⟩
  rw [diag,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases h : x=y ∧ c=d
  · obtain ⟨rfl,rfl⟩ := h
    fin_cases i <;> fin_cases j <;> norm_num [half,liftSpin,halfSpin]
  · simp [half,liftSpin,h]

#print axioms XuGap.WardTaper.paired
#print axioms XuGap.WardTaper.channels
#print axioms XuGap.WardTaper.paired_channels
#print axioms XuGap.WardTaper.paired_advance
#print axioms XuGap.WardTaper.paired_diag
#print axioms XuGap.WardTaper.half_diag

end XuGap.WardTaper
