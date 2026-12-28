import XuGap.PairLadder

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The two degree-two combinations form a rotation pair
-/

variable {R : Type} [Ring R] [Algebra ℂ R]

def along (s : ℂ) (a b c d : R) := (-s) • (a*b + c*d)

def across (a b c d : R) := -(c*b + a*d)

theorem along_action {G a b c d : R} {s : ℂ}
    (hs : s*s = 1)
    (ha : bracket G a = s • c) (hc : bracket G c = s • a)
    (hb : bracket G b = s • d) (hd : bracket G d = s • b) :
    bracket G (along s a b c d) = (2:ℂ) • across a b c d := by
  simp only [along,bracket_smul,bracket_add,bracket_mul,ha,hb,hc,hd,
    Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_add,smul_smul,neg_mul,hs,
    neg_one_smul,two_smul,across]
  abel

theorem across_action {G a b c d : R} {s : ℂ}
    (ha : bracket G a = s • c) (hc : bracket G c = s • a)
    (hb : bracket G b = s • d) (hd : bracket G d = s • b) :
    bracket G (across a b c d) = (2:ℂ) • along s a b c d := by
  have h (r : R) : bracket G (-r) = -bracket G r := by
    simp only [bracket,mul_neg,neg_mul]
    abel
  simp only [across,h,bracket_add,bracket_mul,ha,hb,hc,hd,
    Algebra.smul_mul_assoc,Algebra.mul_smul_comm,two_smul,along,neg_smul,smul_add]
  abel

theorem coupled {G a b c d : R} {s : ℂ}
    (hs : s*s = 1)
    (ha : bracket G a = s • c) (hc : bracket G c = s • a)
    (hb : bracket G b = s • d) (hd : bracket G d = s • b) :
    Rotating G (along s a b c d) (across a b c d) :=
  ⟨along_action hs ha hc hb hd,across_action ha hc hb hd⟩

#print axioms XuGap.OriginalMeasure.Occupied.along_action
#print axioms XuGap.OriginalMeasure.Occupied.across_action
#print axioms XuGap.OriginalMeasure.Occupied.coupled

end XuGap.OriginalMeasure.Occupied
