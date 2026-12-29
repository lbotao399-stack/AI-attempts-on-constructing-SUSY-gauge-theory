import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The functional-calculus multiplier and the chiral loss in faces.md. -/
namespace Overlap.Rough

theorem norm_loss {c x : ℝ} (hc : c^2 ≤ 18*(6*(1/60:ℝ)^2))
    (hx : x ≤ 1/10+c) : x ≤ 274/1000 := by nlinarith

theorem root_loss {x : ℝ} (hx : x ≤ 274/1000) :
    2*(1-Real.sqrt (1-x)) ≤ x + 293/1000*x^2 := by
  let z := Real.sqrt (1-x)
  have z0 : 0 ≤ z := Real.sqrt_nonneg _
  have hz : z^2 = 1-x := Real.sq_sqrt (by linarith)
  have hz1 : 85/100 ≤ z := by nlinarith
  have h2 : (1:ℝ) ≤ 293/1000*(1+z)^2 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (1-z))
  have h4 : (1-z)^2*(1+z)^2 = x^2 := by
    rw [← mul_pow]
    congr 1
    nlinarith
  change 2*(1-z) ≤ _
  linarith

/-- p, f, c and x2 concern a single chiral input, B is the weighted
sum of squared adjoint chords. -/
theorem chiral_loss {p p2 f2 c2 x2 B : ℝ}
    (hp : p2 ≤ 1/10*p) (joint : 2*f2 + c2 ≤ 12*B)
    (triangle : x2 ≤ 2*p2 + 2*f2 + c2) : x2 ≤ 1/5*p + 12*B := by
  linarith

theorem polar_form {e d p f x2 B g : ℝ}
    (he : 0 ≤ e) (hb : 0 ≤ B)
    (hpolar : e ≤ 28*d + p + f + 293/1000*x2)
    (hx : x2 ≤ 1/5*p + 12*B)
    (hp : p ≤ 126/10000*e + 126/1000*B)
    (hf : f ≤ g + 252/10000*e) :
    961/1000*e ≤ 28*d + g + 365/100*B := by
  linarith

theorem choose_sign {e x y : ℝ} (h : x^2 + y^2 ≤ 8*e) :
    x^2 ≤ 4*e ∨ y^2 ≤ 4*e := by
  by_cases h' : x^2 ≤ 4*e
  · exact Or.inl h'
  · exact Or.inr (by linarith)

theorem projected_weight {g : ℝ} (hg : g^2 ≤ 4 * (27/4 : ℝ)) :
    Real.sqrt (8/3)*g ≤ 849/100 := by
  have h : (Real.sqrt (8/3)*g)^2 ≤ 72 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8/3)]
    linarith
  nlinarith

theorem potential_two {B g V : ℝ} (hg : g^2 ≤ 4*(27/4 : ℝ))
    (hb : B^2 ≤ (1/60)^2 * 48 * (27/4 : ℝ))
    (hv : 961/1000*V ≤ Real.sqrt (8/3)*g + 365/100*B) : V < 10 := by
  have h : B ≤ 3/10 := by nlinarith
  linarith [projected_weight hg]

theorem potential_sup {V : ℝ}
    (hv : 961/1000*V ≤ 4*(1/60) + 365/100*6*(1/60)^2) :
    V < 8/100 := by linarith

#print axioms Overlap.Rough.norm_loss
#print axioms Overlap.Rough.root_loss
#print axioms Overlap.Rough.chiral_loss
#print axioms Overlap.Rough.polar_form
#print axioms Overlap.Rough.choose_sign
#print axioms Overlap.Rough.projected_weight
#print axioms Overlap.Rough.potential_two
#print axioms Overlap.Rough.potential_sup

end Overlap.Rough
