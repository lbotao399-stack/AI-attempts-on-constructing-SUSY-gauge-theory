import XuGap.RealPolarity

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Flat Wilson frames

Only the shift commutators vanish. The Clifford factors keep their order.
-/

open XuGap.ActualU1WilsonGapAlgebraU01 (WilsonFrame)

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
variable (W : WilsonFrame I)

def Flat := ∀ i j, Commute (W.T i) (W.T j)

def evenPart : Matrix I I ℂ := -1 + ∑ i, W.lap i

def term (i : Fin 4) : Matrix I I ℂ := W.gamma i * W.diff i

def oddPart : Matrix I I ℂ := ∑ i, term W i

omit [Nonempty I] in
theorem split_wilson : W.H0 = evenPart W + oddPart W := by
  unfold WilsonFrame.H0 WilsonFrame.inc evenPart oddPart term
  rw [sum_add_distrib,add_assoc]

theorem even_star : star (evenPart W) = evenPart W := by
  simp [evenPart,star_add,star_neg,star_sum,W.lap_star]

theorem term_star (i : Fin 4) : star (term W i) = -term W i := by
  rw [term,star_mul,W.gammaSA,W.diff_skew,neg_mul,(W.spin_diff i i).eq]

theorem odd_star : star (oddPart W) = -oddPart W := by
  simp only [oddPart,star_sum,term_star,sum_neg_distrib]

variable (h : Flat W)
include h

omit [Nonempty I] in
theorem shift_star_commute (i j : Fin 4) : Commute (W.T i) (star (W.T j)) := by
  show W.T i * star (W.T j) = star (W.T j) * W.T i
  calc
    _ = (star (W.T j) * W.T j) * W.T i * star (W.T j) := by rw [W.shiftL,one_mul]
    _ = _ := by
      rw [mul_assoc _ (W.T j) (W.T i),(h j i).eq,← mul_assoc,mul_assoc _ (W.T j),
        W.shiftR,mul_one]

omit [Nonempty I] in
theorem shift_diff_commute (i j : Fin 4) : Commute (W.T i) (W.diff j) :=
  ((h i j).sub_right (shift_star_commute W h i j)).smul_right _

omit [Nonempty I] in
theorem star_diff_commute (i j : Fin 4) : Commute (star (W.T i)) (W.diff j) :=
  ((shift_star_commute W h j i).symm.sub_right (h i j).star_star).smul_right _

omit [Nonempty I] in
theorem diff_commute (i j : Fin 4) : Commute (W.diff i) (W.diff j) :=
  ((shift_diff_commute W h i j).sub_left (star_diff_commute W h i j)).smul_left _

theorem even_odd_commute : Commute (evenPart W) (oddPart W) := by
  refine (Commute.one_left _).neg_left.add_left (Commute.sum_left _ _ _ ?_)
  intro i _
  apply Commute.sum_right
  intro j _
  exact (W.spin_lap j i).symm.mul_right ((Commute.one_left _).sub_left
    (((shift_diff_commute W h i j).add_left (star_diff_commute W h i j)).smul_left _))

theorem flat_normal : Commute W.H0 (star W.H0) := by
  rw [split_wilson,star_add,even_star,odd_star,← sub_eq_add_neg]
  have t := even_odd_commute W h
  exact ((Commute.refl _).sub_right t).add_left (t.symm.sub_right (Commute.refl _))

theorem odd_clifford (i j : Fin 4) (hne : i ≠ j) :
    term W i * term W j = -(term W j * term W i) := by
  unfold term
  rw [mul_assoc (W.gamma i),← mul_assoc (W.diff i),← (W.spin_diff j i).eq,
    mul_assoc (W.gamma j),← mul_assoc (W.gamma i),W.cliff i j hne,neg_mul,
    (diff_commute W h i j).eq]
  rw [mul_assoc (W.gamma j) (W.diff j),← mul_assoc (W.diff j),← (W.spin_diff i j).eq]
  simp only [mul_assoc]

#print axioms XuGap.OriginalMeasure.split_wilson
#print axioms XuGap.OriginalMeasure.even_star
#print axioms XuGap.OriginalMeasure.term_star
#print axioms XuGap.OriginalMeasure.odd_star
#print axioms XuGap.OriginalMeasure.shift_star_commute
#print axioms XuGap.OriginalMeasure.shift_diff_commute
#print axioms XuGap.OriginalMeasure.star_diff_commute
#print axioms XuGap.OriginalMeasure.diff_commute
#print axioms XuGap.OriginalMeasure.even_odd_commute
#print axioms XuGap.OriginalMeasure.flat_normal
#print axioms XuGap.OriginalMeasure.odd_clifford

end XuGap.OriginalMeasure
