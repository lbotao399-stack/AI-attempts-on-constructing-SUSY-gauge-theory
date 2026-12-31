import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace CleanBoxHarmonic

/-- Anchored frame variables: deleting the center zero coordinate
gives the strict finite score Hessian reserve. -/
theorem anchored_cauchy {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (o : ι) (b : ι → ℝ) (ho : o ∈ s) (hb : b o=0) :
    (∑ i ∈ s, b i)^2 ≤ ((s.card : ℝ)-1)*∑ i ∈ s, (b i)^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (s.erase o) (fun _ : ι => (1:ℝ)) b
  have hsum : (∑ i ∈ s.erase o, b i) = ∑ i ∈ s, b i := by
    have he := Finset.sum_erase_add s b ho
    simpa [hb] using he
  have hsq : (∑ i ∈ s.erase o, (b i)^2) = ∑ i ∈ s, (b i)^2 := by
    have he := Finset.sum_erase_add s (fun i => (b i)^2) ho
    simpa [hb] using he
  have hc : ((s.erase o).card : ℝ)=(s.card : ℝ)-1 := by
    rw [Finset.card_erase_of_mem ho, Nat.cast_sub (Finset.card_pos.mpr ⟨o,ho⟩)]
    norm_num
  simpa [hsum,hsq,hc] using h

/-- Scalar anchored pair-average Hessian gap after Cauchy. -/
theorem frame_gap (n b2 total2 : ℝ) (hn : 0<n)
    (h : total2≤(n-1)*b2) :
    2/n*b2-2/n^2*total2 ≥ 2/n^2*b2 := by
  have hn2 : 0<n^2 := sq_pos_of_pos hn
  apply (le_of_mul_le_mul_right ?_ hn2)
  calc
    (2/n^2*b2)*n^2 = 2*b2 := by field_simp
    _ ≤ 2*n*b2-2*total2 := by linarith
    _ = (2/n*b2-2/n^2*total2)*n^2 := by field_simp

/-- Local differential reconstruction perturbation absorption. -/
theorem absorb_derivative_gap (v2 E C err : ℝ)
    (hv : 0≤v2) (hC : 0<C) (he : err≤1/2) (h : v2≤C*E+err*v2) :
    v2/(2*C)≤E := by
  have he' := mul_le_mul_of_nonneg_right he hv
  apply (div_le_iff₀ (show 0<2*C by positivity)).2
  nlinarith

/-- Price chain-rule and Pf/Haar reserve, after local overlap total. -/
theorem hessian_reserve (v2 E gap err H beta P total : ℝ)
    (hv : 0≤v2) (hb : 0≤beta)
    (hgap : gap*v2≤E) (herr : err≤gap/4)
    (hH : E/2-err*v2≤H)
    (hP : P≤beta*gap/8)
    (ht : beta*H-P*v2≤total) :
    beta*gap/8*v2≤total := by
  have h1 := mul_le_mul_of_nonneg_right herr hv
  have h2 : gap/4*v2≤H := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 hb
  have h4 := mul_le_mul_of_nonneg_right hP hv
  nlinarith

/-- Scalar quadratic error of a weighted Hessian Schur bound. -/
theorem schur_point (a x y : ℝ) (ha : 0≤a) :
    a * |x| * |y| ≤ a*(x^2+y^2)/2 := by
  have h : 2 * |x| * |y|≤x^2+y^2 := by
    nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
  have ht := mul_le_mul_of_nonneg_left h ha
  nlinarith

/-- Weighted Neumann gradient energy reserve (x,y are L² norms). -/
theorem neumann_gradient (x y beta gap : ℝ)
    (hx : 0≤x) (hy : 0≤y) (hb : 0<beta) (hg : 0<gap)
    (h : beta*gap/4*x^2≤x*y) :
    x≤4*y/(beta*gap) := by
  by_cases hx0 : x=0
  · subst x; positivity
  · have hxpos : 0<x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hh : beta*gap/4*x≤y := by
      apply (le_of_mul_le_mul_right ?_ hxpos)
      nlinarith
    apply (le_div_iff₀ (mul_pos hb hg)).2
    nlinarith

/-- Exponential triangle for exterior derivative column payment. -/
theorem boundary_weight (k di dj dij : ℝ) (hk : 0≤k)
    (h : di≤dj+dij) :
    Real.exp (-k*dj)≤Real.exp (-k*di)*Real.exp (k*dij) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left h hk]

/-- Conditional restoration price from two truncation exits plus a good
boundary event. e1,e2 and bad are already true averaged probabilities. -/
theorem restore_transport (a e1 e2 bad t cost : ℝ)
    (ha : 0≤a) (he1 : e1≤t) (he2 : e2≤t) (hb : bad≤t) :
    cost+2*a*e1+2*a*e2+2*a*bad≤cost+6*a*t := by
  nlinarith [mul_le_mul_of_nonneg_left he1 ha,mul_le_mul_of_nonneg_left he2 ha,mul_le_mul_of_nonneg_left hb ha]

#print axioms anchored_cauchy
#print axioms frame_gap
#print axioms absorb_derivative_gap
#print axioms hessian_reserve
#print axioms schur_point
#print axioms neumann_gradient
#print axioms boundary_weight
#print axioms restore_transport

end CleanBoxHarmonic
