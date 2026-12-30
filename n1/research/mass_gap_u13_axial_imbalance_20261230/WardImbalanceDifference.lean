import XuGap.WardImbalanceRemainder
import XuGap.WardImbalanceOriginal

/-!
# An exact ratio of two chiral mass partitions at one geometric mean
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardImbalance

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)

def excess (t : ℝ) := response r m t + response r m (-t) - 2

def moment := ∫ U, (indexValue r U:ℝ)^2 ∂law r m

variable (hm : 0 < m)
include hm

theorem exp_int (t : ℝ) :
    Integrable (fun U => Real.exp (t * (indexValue r U:ℝ)/2)) (law r m) :=
  integrable_charge r m hm (f := fun x => Real.exp (t*x/2)) (by fun_prop)

theorem cost_int (t : ℝ) :
    Integrable (fun U => cost (t * (indexValue r U:ℝ)/2)) (law r m) :=
  integrable_charge r m hm (f := fun x => cost (t*x/2)) (by unfold cost; fun_prop)

theorem sq_int :
    Integrable (fun U => (indexValue r U:ℝ)^2) (law r m) :=
  integrable_charge r m hm (f := fun x : ℝ => x^2) (by fun_prop)

theorem excess_eq (t : ℝ) :
    excess r m t = ∫ U, cost (t * (indexValue r U:ℝ)/2) ∂law r m := by
  letI : IsProbabilityMeasure (law r m) := normalized _ _ r.geometry.even hm
  have ha (x : ℝ) : cost (t*x/2) =
      Real.exp (t*x/2) + Real.exp ((-t)*x/2) - 2 := by
    rw [cost,neg_mul,neg_div]
  simp_rw [ha]
  have hs : Integrable (fun U => Real.exp (t*(indexValue r U:ℝ)/2) +
      Real.exp ((-t)*(indexValue r U:ℝ)/2)) (law r m) :=
    (exp_int r m hm t).add (exp_int r m hm (-t))
  rw [integral_sub hs (integrable_const (2:ℝ)),
    integral_add (exp_int r m hm t) (exp_int r m hm (-t)),excess,
    response_eq r m hm,response_eq r m hm,integral_const]
  simp

theorem symmetric (t : ℝ) :
    excess r m t = (totalAt r (m*Real.exp t) (m*Real.exp (-t)) +
      totalAt r (m*Real.exp (-t)) (m*Real.exp t) -
      2*totalAt r m m) / total r.geometry.n r.beta m := by
  rw [excess,response,response,neg_neg,total_diagonal r m hm,sub_div,add_div,
    mul_div_cancel_right₀ _ (total_pos _ _ r.geometry.even hm).ne']

#print axioms XuGap.WardImbalance.excess
#print axioms XuGap.WardImbalance.moment
#print axioms XuGap.WardImbalance.exp_int
#print axioms XuGap.WardImbalance.cost_int
#print axioms XuGap.WardImbalance.sq_int
#print axioms XuGap.WardImbalance.excess_eq
#print axioms XuGap.WardImbalance.symmetric

end XuGap.WardImbalance
