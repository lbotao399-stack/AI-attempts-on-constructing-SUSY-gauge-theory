import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! The one physical fine force derivative is taken through a real
left-link curve. Keep the actual whole collar in a fixed owner
roster; no division by that collar or by a flagged coefficient. -/
noncomputable section
open Filter Topology
open scoped BigOperators
namespace Paper.Step25WholeFlagDerivative

theorem collar_zero_derivative {r:ℝ→ℝ} {x:ℝ}
    (hn:∀ y,0≤r y) (hz:r x=0):
    deriv r x=0:=by
  have h:IsLocalMin r x:=Eventually.of_forall (fun y=>by rw [hz]; exact hn y)
  exact h.deriv_eq_zero

def wilsonCollar (β:ℂ) (V r:ℝ→ℂ) (x:ℝ):ℂ:=
  Complex.exp (-β*V x)*r x

theorem wilsonCollar_derivative {V r:ℝ→ℂ} {v' r':ℂ} {x:ℝ} (β:ℂ)
    (hv:HasDerivAt V v' x) (hr:HasDerivAt r r' x):
    HasDerivAt (wilsonCollar β V r)
      (Complex.exp (-β*V x)*(-β*v'*r x+r')) x:=by
  have h:HasDerivAt (fun t=>Complex.exp (-β*V t))
      (Complex.exp (-β*V x)*(-β*v')) x:=(hv.const_mul (-β)).cexp
  change HasDerivAt (fun t=>Complex.exp (-β*V t)*r t)
    (Complex.exp (-β*V x)*(-β*v'*r x+r')) x
  have he:Complex.exp (-β*V x)*(-β*v'*r x+r')=
      Complex.exp (-β*V x)*(-β*v')*r x+Complex.exp (-β*V x)*r':=by ring
  rw [he]
  exact h.mul hr

theorem real_collar_zero_force {V:ℝ→ℂ} {r:ℝ→ℝ} {v':ℂ} {x:ℝ} (β:ℂ)
    (hv:HasDerivAt V v' x) (hr:DifferentiableAt ℝ r x)
    (hn:∀ y,0≤r y) (hz:r x=0):
    HasDerivAt (wilsonCollar β V (fun t=>(r t:ℂ))) 0 x:=by
  have hc:=hr.hasDerivAt.ofReal_comp
  have hh:=wilsonCollar_derivative β hv hc
  simpa [hz,collar_zero_derivative hn hz] using hh

variable {I:Type*} [DecidableEq I]

def wholeFlag (reserve:ℝ→ℂ) (D:Finset I) (r:I→ℝ→ℂ) (x:ℝ):ℂ:=
  Complex.exp (reserve x)*∏ i∈D,r i x

def wholeFlagMark (reserve:ℝ→ℂ) (v':ℂ) (D:Finset I) (r:I→ℝ→ℂ) (r':I→ℂ) (x:ℝ):ℂ:=
  Complex.exp (reserve x)*(v'*(∏ i∈D,r i x)+∑ i∈D,(∏ j∈D.erase i,r j x)*r' i)

theorem wholeFlag_derivative {reserve:ℝ→ℂ} {v':ℂ} {D:Finset I}
    {r:I→ℝ→ℂ} {r':I→ℂ} {x:ℝ}
    (hv:HasDerivAt reserve v' x) (hr:∀ i∈D,HasDerivAt (r i) (r' i) x):
    HasDerivAt (wholeFlag reserve D r) (wholeFlagMark reserve v' D r r' x) x:=by
  have hP:=HasDerivAt.fun_finsetProd hr
  have h:=hv.cexp.mul hP
  change HasDerivAt (fun t=>Complex.exp (reserve t)*∏ i∈D,r i t)
    (Complex.exp (reserve x)*(v'*(∏ i∈D,r i x)+∑ i∈D,(∏ j∈D.erase i,r j x)*r' i)) x
  simp only [smul_eq_mul] at h
  rw [mul_add,←mul_assoc]
  exact h

theorem wholeFlag_empty (reserve:ℝ→ℂ) (v':ℂ) (r:I→ℝ→ℂ) (r':I→ℂ) (x:ℝ):
    wholeFlagMark reserve v' ∅ r r' x=Complex.exp (reserve x)*v':=by
  simp [wholeFlagMark]

theorem wholeFlagMark_price (reserve:ℝ→ℂ) (v':ℂ) (D:Finset I)
    (r:I→ℝ→ℂ) (r':I→ℂ) (x:ℝ) (hr:∀ i∈D,‖r i x‖≤1):
    ‖wholeFlagMark reserve v' D r r' x‖≤
      Real.exp (reserve x).re*(‖v'‖+∑ i∈D,‖r' i‖):=by
  have hprod : ∀ S:Finset I,S⊆D→‖∏ i∈S,r i x‖≤1:=by
    intro S hS
    rw [norm_prod]
    exact Finset.prod_le_one (fun i hi=>norm_nonneg _) (fun i hi=>hr i (hS hi))
  rw [wholeFlagMark,norm_mul,Complex.norm_exp]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  apply (norm_add_le _ _).trans
  refine add_le_add ?_ ?_
  · rw [norm_mul]
    simpa using mul_le_mul_of_nonneg_left (hprod D (Finset.Subset.rfl)) (norm_nonneg v')
  · apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i hi
    rw [norm_mul]
    simpa using mul_le_mul_of_nonneg_right (hprod (D.erase i) (Finset.erase_subset _ _)) (norm_nonneg (r' i))

/-- The actual coefficient of a roster of distinct flags is their
whole product, not a logarithmic derivative of any flag. -/
def coefficient (D:Finset I) (G:I→ℝ→ℂ) (x:ℝ):ℂ:=∏ i∈D,G i x

theorem coefficient_derivative {D:Finset I} {G:I→ℝ→ℂ} {G':I→ℂ} {x:ℝ}
    (hG:∀ i∈D,HasDerivAt (G i) (G' i) x):
    HasDerivAt (coefficient D G)
      (∑ i∈D,(∏ j∈D.erase i,G j x)*G' i) x:=by
  change HasDerivAt (fun t=>∏ i∈D,G i t)
    (∑ i∈D,(∏ j∈D.erase i,G j x)*G' i) x
  simpa only [smul_eq_mul] using HasDerivAt.fun_finsetProd hG

/-- A physical external raw source has its own variation if it
depends on the chart coordinate. Differentiate its product with
the actual marked coefficient, retaining BOTH terms. -/
theorem coefficient_external_derivative {D:Finset I} {G:I→ℝ→ℂ} {G':I→ℂ}
    {F:ℝ→ℂ} {F':ℂ} {x:ℝ}
    (hG:∀ i∈D,HasDerivAt (G i) (G' i) x) (hF:HasDerivAt F F' x):
    HasDerivAt (fun t=>coefficient D G t*F t)
      ((∑ i∈D,(∏ j∈D.erase i,G j x)*G' i)*F x+coefficient D G x*F') x:=
  (coefficient_derivative hG).mul hF

end Paper.Step25WholeFlagDerivative
#print axioms Paper.Step25WholeFlagDerivative.collar_zero_derivative
#print axioms Paper.Step25WholeFlagDerivative.wilsonCollar_derivative
#print axioms Paper.Step25WholeFlagDerivative.real_collar_zero_force
#print axioms Paper.Step25WholeFlagDerivative.wholeFlag_derivative
#print axioms Paper.Step25WholeFlagDerivative.wholeFlag_empty
#print axioms Paper.Step25WholeFlagDerivative.wholeFlagMark_price
#print axioms Paper.Step25WholeFlagDerivative.coefficient_derivative
#print axioms Paper.Step25WholeFlagDerivative.coefficient_external_derivative
