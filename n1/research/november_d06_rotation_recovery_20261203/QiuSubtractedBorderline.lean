import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Exp

namespace QiuSubtractedBorderline

def e2 (a b c d : ℝ) := a*b+a*c+a*d+b*c+b*d+c*d
def e3 (a b c d : ℝ) := a*b*c+a*b*d+a*c*d+b*c*d
def e4 (a b c d : ℝ) := a*b*c*d

theorem pair_e2 (a b c d : ℝ) : e2 a b c d = a*b+(a+b)*(c+d)+c*d := by unfold e2; ring
theorem pair_e3 (a b c d : ℝ) : e3 a b c d = a*b*(c+d)+(a+b)*c*d := by unfold e3; ring
theorem pair_e4 (a b c d : ℝ) : e4 a b c d = (a*b)*(c*d) := by unfold e4; ring

theorem axial2 (p L : ℝ) : e2 (p-L) L 0 0=(p-L)*L := by unfold e2; ring
theorem axial3 (p L : ℝ) : e3 (p-2*L) L L 0=(p-2*L)*L^2 := by unfold e3; ring
theorem axial4 (p L : ℝ) : e4 (p-3*L) L L L=(p-3*L)*L^3 := by unfold e4; ring

theorem diag2 (p L : ℝ) : ((p-L)-L)^2/4=(p-2*L)^2/4 := by ring
theorem diag3 (p L : ℝ) : ((p-2*L)-L)^2*L/4=(p-3*L)^2*L/4 := by ring
theorem diag4 (p L : ℝ) : ((p-3*L)-L)^2*L^2/4=(p-4*L)^2*L^2/4 := by ring

theorem axial_top_negative (p L k : ℝ) (r : ℕ) (hp : p≤0) (hL : 0<L) (hk : 0<k) :
    (p-k*L)*L^r < 0 := by
  have h1 : p-k*L<0 := by linarith [mul_pos hk hL]
  exact mul_neg_of_neg_of_pos h1 (pow_pos hL _)

theorem diagonal_top_positive (p L k : ℝ) (r : ℕ) (hp : p≤0) (hL : 0<L) (hk : 0<k) :
    0 < (p-k*L)^2*L^r/4 := by
  have h1 : p-k*L<0 := by linarith [mul_pos hk hL]
  have h2 : 0 < (p-k*L)^2 := by nlinarith [mul_pos (neg_pos.mpr h1) (neg_pos.mpr h1)]
  positivity

theorem rebase_numerator (P A u : ℝ) :
    (P-A)^2=(A-u)^2-(P-u)*(A-u)+(P-A)*(P-u) := by ring

theorem residue_multiplier (s A : ℝ) : ((-s)-A)^2=(A+s)^2 := by ring

#print axioms pair_e2
#print axioms pair_e3
#print axioms pair_e4
#print axioms axial2
#print axioms axial3
#print axioms axial4
#print axioms diag2
#print axioms diag3
#print axioms diag4
#print axioms axial_top_negative
#print axioms diagonal_top_positive
#print axioms rebase_numerator
#print axioms residue_multiplier
end QiuSubtractedBorderline
