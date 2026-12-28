import XuGap.DoubleBra

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Commutator rules for quadratic CAR operators
-/

variable {R : Type} [Ring R]

def bracket (G A : R) : R := G * A - A * G

theorem bracket_mul (G A B : R) :
    bracket G (A * B) = bracket G A * B + A * bracket G B := by
  simp only [bracket,sub_mul,mul_sub,mul_assoc]
  abel

theorem bracket_sum {ι : Type} [Fintype ι] (f : ι → R) (A : R) :
    bracket (∑ i, f i) A = ∑ i, bracket (f i) A := by
  simp only [bracket,sum_mul,mul_sum,sum_sub_distrib]

theorem bracket_diff (A B T : R) :
    bracket (A - B) T = bracket A T - bracket B T := by
  simp only [bracket,sub_mul,mul_sub]
  abel

theorem bracket_add (G A B : R) :
    bracket G (A+B) = bracket G A + bracket G B := by
  simp only [bracket,add_mul,mul_add]
  abel

theorem bracket_sub (G A B : R) :
    bracket G (A-B) = bracket G A - bracket G B := by
  simp only [bracket,sub_mul,mul_sub]
  abel

variable [Algebra ℂ R]

theorem bracket_smul (G A : R) (c : ℂ) :
    bracket G (c • A) = c • bracket G A := by
  rw [bracket,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,← smul_sub]
  rfl

theorem car_bracket {A B C : R} {a b : ℂ}
    (hA : A * C + C * A = a • (1:R)) (hB : B * C + C * B = b • (1:R)) :
    bracket (A*B) C = b • A - a • B := by
  calc
    _ = A * (B*C + C*B) - (A*C + C*A) * B := by
      simp only [bracket,mul_add,add_mul,mul_assoc]
      abel
    _ = _ := by rw [hA,hB,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,mul_one,one_mul]

theorem car_zero {A B : R} (h : A * B + B * A = 0) :
    A * B + B * A = (0:ℂ) • (1:R) := by rw [h,zero_smul]

#print axioms XuGap.OriginalMeasure.Occupied.bracket_mul
#print axioms XuGap.OriginalMeasure.Occupied.bracket_sum
#print axioms XuGap.OriginalMeasure.Occupied.bracket_diff
#print axioms XuGap.OriginalMeasure.Occupied.bracket_add
#print axioms XuGap.OriginalMeasure.Occupied.bracket_sub
#print axioms XuGap.OriginalMeasure.Occupied.bracket_smul
#print axioms XuGap.OriginalMeasure.Occupied.car_bracket
#print axioms XuGap.OriginalMeasure.Occupied.car_zero

end XuGap.OriginalMeasure.Occupied
