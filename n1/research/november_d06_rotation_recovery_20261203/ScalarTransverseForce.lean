import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
set_option autoImplicit false
theorem score_split (d beta v b : ℝ) :
    d=(beta*v-b)+(d-beta*v+b) := by ring
theorem plaquette_score (q beta v b : ℝ) :
    1-q=1-(3*q-beta*v+b)/3-beta*v/3+b/3 := by ring
theorem primitive_quarter (a b : ℝ) (h : a=b) :
    (a+b)/4=a/2 := by linarith
theorem poisson_mode (g lam : ℝ) (h : lam ≠ 0) :
    -lam*(-g/lam)=g := by field_simp
theorem covariance_telescoping (qx qy rx ry sx sy : ℝ)
    (hx : qx=rx+sx) (hy : qy=ry+sy) :
    qx*qy-rx*ry = sx*ry+qx*sy := by rw [hx,hy]; ring
theorem transverse_pairing {ι : Type} (I : Finset ι) (b ph : ι → ℝ)
    (h : ∀ i ∈ I, b i=0) : ∑ i ∈ I, b i*ph i=0 := by
  apply Finset.sum_eq_zero
  intro i hi
  simp [h i hi]
#print axioms score_split
#print axioms plaquette_score
#print axioms primitive_quarter
#print axioms poisson_mode
#print axioms covariance_telescoping
#print axioms transverse_pairing
