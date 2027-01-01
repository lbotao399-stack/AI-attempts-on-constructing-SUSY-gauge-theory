import WilsonCompare.Wilson

/-! Longitudinal spin projections and a unitary on one spin component. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate ComplexOrder
open XuGap.ActualU1WilsonGapAlgebraU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1MatrixSpectralU01
open XuGap.ActualFiniteSU2OverlapU01 (signCoeff)
open IndexTransport
namespace WilsonCompare

variable {I : Type} [Fintype I] [DecidableEq I]

def plus (W : WilsonFrame I) (i : Fin 4) := (1/2:ℂ) • (1 + W.gamma i)
def minus (W : WilsonFrame I) (i : Fin 4) := 1 - plus W i

variable (W : WilsonFrame I) (i : Fin 4)

theorem plus_star : star (plus W i) = plus W i := by
  simp [plus,star_add,star_smul,W.gammaSA]

theorem plus_sq : plus W i * plus W i = plus W i := by
  simp only [plus,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,add_mul,mul_add,
    one_mul,mul_one,W.gammaSq]
  module

theorem minus_star : star (minus W i) = minus W i := by
  rw [minus,star_sub,star_one,plus_star]

theorem plus_minus : plus W i * minus W i = 0 := by
  rw [minus,mul_sub,mul_one,plus_sq,sub_self]

theorem minus_plus : minus W i * plus W i = 0 := by
  rw [minus,sub_mul,one_mul,plus_sq,sub_self]

theorem minus_sq : minus W i * minus W i = minus W i := by
  rw [show minus W i * minus W i = (1-plus W i)*minus W i from rfl,
    sub_mul,one_mul,plus_minus,sub_zero]

theorem plus_move : Commute (plus W i) (W.T i) :=
  ((Commute.one_left _).add_left (W.spins i i)).smul_left _

theorem minus_move : Commute (minus W i) (W.T i) :=
  (Commute.one_left _).sub_left (plus_move W i)

theorem plus_back : Commute (plus W i) (star (W.T i)) :=
  by
    have q := (plus_move W i).star_star
    rwa [plus_star] at q

theorem minus_back : Commute (minus W i) (star (W.T i)) :=
  (Commute.one_left _).sub_left (plus_back W i)

theorem inc_formula : W.inc i =
    1 - (minus W i * W.T i + plus W i * star (W.T i)) := by
  simp only [WilsonFrame.inc,WilsonFrame.lap,WilsonFrame.diff,minus,plus,
    Algebra.smul_mul_assoc,Algebra.mul_smul_comm,add_mul,mul_add,sub_mul,
    mul_sub,one_mul]
  module

end WilsonCompare

#print axioms WilsonCompare.plus_star
#print axioms WilsonCompare.plus_sq
#print axioms WilsonCompare.minus_star
#print axioms WilsonCompare.plus_minus
#print axioms WilsonCompare.minus_plus
#print axioms WilsonCompare.minus_sq
#print axioms WilsonCompare.plus_move
#print axioms WilsonCompare.minus_move
#print axioms WilsonCompare.plus_back
#print axioms WilsonCompare.minus_back
#print axioms WilsonCompare.inc_formula
