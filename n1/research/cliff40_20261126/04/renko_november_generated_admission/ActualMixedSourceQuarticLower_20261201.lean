import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ActualMixedSourceQuarticLower

theorem paired_minor (f d : ℂ) :
    f*(starRingEnd ℂ f)-d*(-starRingEnd ℂ d) =
      (↑(Complex.normSq f+Complex.normSq d) : ℂ) := by
  rw [mul_neg, sub_neg_eq_add, Complex.mul_conj, Complex.mul_conj, Complex.ofReal_add]

theorem paired_minor_nonnegative (f d : ℂ) :
    Complex.normSq f ≤ Complex.normSq f + Complex.normSq d :=
  le_add_of_nonneg_right (Complex.normSq_nonneg _)

theorem nonembedded_mass (x y : ℝ) (h1 : x ≤ 44*y)
    (h2 : 1 ≤ 10*(x+y)) : (1:ℝ)/450 ≤ y := by linarith

theorem restricted_read (n q p : ℝ) (h1 : q ≤ 11*n)
    (h2 : p ≤ 11*n+q) : p ≤ 22*n := by linarith

theorem close_minor_lower (b err q : ℝ) (_hb : 0 < b)
    (he : err ≤ b/2) (hq : b-err ≤ q) : b/2 ≤ q := by linarith

theorem signed_channel (a b c : ℝ) :
    (a-b+c)/3 = a/3-(b-c)/3 := by ring

#print axioms paired_minor
#print axioms paired_minor_nonnegative
#print axioms nonembedded_mass
#print axioms restricted_read
#print axioms close_minor_lower
#print axioms signed_channel
end ActualMixedSourceQuarticLower
