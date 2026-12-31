import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
namespace SourceRadiusCommonContactInvoice

/-- The pre-late-B quadratic source gate is genuinely strict. -/
theorem pre_stage_gate (c I r : ℝ) (hc : 0≤c) (hI : 0≤I)
    (hr : r^2≤1/(2*(c+1)*(I+1))) : (I+1)*c*r^2≤1/2 := by
  have hp : 0<2*(c+1)*(I+1) := by positivity
  have h := (le_div_iff₀ hp).1 hr
  have h0 : 0≤r^2*(I+1) := mul_nonneg (sq_nonneg r) (by linarith)
  have h1 : r^2*(I+1)*c≤r^2*(I+1)*(c+1) :=
    mul_le_mul_of_nonneg_left (by linarith) h0
  nlinarith only [h,h1]

/-- Choosing a genuinely undeclared radius at a fixed level can
meet any two supplied strict positive scalar margins. No previously
declared radius is modified by this existence lemma. -/
theorem positive_new_declaration (r0 eps delta C1 C2 T1 T2 : ℝ)
    (hr0 : 0<r0) (he : 0<eps) (hd : 0<delta)
    (hc1 : 0≤C1) (hc2 : 0≤C2) (ht1 : 0≤T1) (ht2 : 0≤T2) :
    ∃ r : ℝ, 0<r ∧ r≤r0 ∧ r≤1 ∧
      r*C1+r^2*C2≤eps ∧ r*T1+r^2*T2≤delta := by
  let r := min r0 (min 1 (min (eps/(C1+C2+1)) (delta/(T1+T2+1))))
  have heDen : 0<C1+C2+1 := by positivity
  have hdDen : 0<T1+T2+1 := by positivity
  have hpos : 0<r := by
    dsimp [r]
    exact lt_min hr0 (lt_min zero_lt_one (lt_min (div_pos he heDen) (div_pos hd hdDen)))
  have h0 : r≤r0 := min_le_left _ _
  have h1 : r≤1 := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : r≤eps/(C1+C2+1) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : r≤delta/(T1+T2+1) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrs : r^2≤r := by nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr h1)]
  refine ⟨r,hpos,h0,h1,?_,?_⟩
  · have h := (le_div_iff₀ heDen).1 h2
    have hu := mul_le_mul_of_nonneg_right hrs hc2
    nlinarith only [h,hu,hpos.le]
  · have h := (le_div_iff₀ hdDen).1 h3
    have hu := mul_le_mul_of_nonneg_right hrs ht2
    nlinarith only [h,hu,hpos.le]

/-- The declared square-root version of the mixed linear/quadratic budget. -/
theorem linear_quadratic_margin (r C1 C2 eps : ℝ)
    (hr : 0≤r) (hc1 : 0≤C1) (hc2 : 0≤C2) (_he : 0≤eps)
    (h1 : r≤eps/(2*(C1+1))) (h2 : r^2≤eps/(2*(C2+1))) :
    r*C1+r^2*C2≤eps := by
  have hA := (le_div_iff₀ (by positivity : 0<2*(C1+1))).1 h1
  have hB := (le_div_iff₀ (by positivity : 0<2*(C2+1))).1 h2
  nlinarith only [hA,hB,hr,sq_nonneg r]

/-- Actual ordered inverse difference; neither D nor Gc commuted. -/
theorem inverse_difference {R : Type*} [Ring R] (A D G Gc : R)
    (hG : G*A=1) (hc : (A+D)*Gc=1) : Gc-G=-(G*D*Gc) := by
  have hh : Gc + G*D*Gc = G := by
    calc
      Gc+G*D*Gc = G*((A+D)*Gc) := by rw [add_mul,mul_add,←mul_assoc,hG,one_mul]; simp [mul_assoc]
      _ = G := by rw [hc,mul_one]
  calc
    Gc-G = Gc-(Gc+G*D*Gc) := congrArg (fun x => Gc-x) hh.symm
    _ = _ := by abel

/-- Root charges across a two-leg matrix product add exactly one term
for each of its three actual supports. -/
theorem three_factor_root (a b c A B C : ℝ) :
    (A*b+a*B)*c+(a*b)*C=A*b*c+a*B*c+a*b*C := by ring

/-- Complete field substitution can use the supplied incoming margin. -/
theorem field_margin (hInt base r T1 T2 hIn : ℝ)
    (hm : r*T1+r^2*T2≤hIn-hInt-base) :
    hInt+(base+r*T1+r^2*T2)≤hIn := by linarith

#print axioms pre_stage_gate
#print axioms positive_new_declaration
#print axioms linear_quadratic_margin
#print axioms inverse_difference
#print axioms three_factor_root
#print axioms field_margin
end SourceRadiusCommonContactInvoice
