import XuGap.WardImbalanceConvex
import XuGap.WardImbalanceMoment

/-!
# Four real mass pairs supply the positive side of the comparison
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardImbalance

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)

def productAt (t : ℝ) := response r m t ^ 3 * response r m (-2*t)

def quartet (t : ℝ) := (productAt r m t + productAt r m (-t))/2

variable (hm : 0 < m)
include hm

theorem quartet_lower (t : ℝ) :
    1 + t^2 * moment r m/8 ≤ quartet r m t := by
  have h := moment_bound r m hm t
  unfold excess at h
  unfold quartet productAt
  linarith only [h,cubic_response r m hm t,cubic_response r m hm (-t)]

theorem quartet_upper (t E : ℝ)
    (hf : productAt r m t ≤ 1+E) (hb : productAt r m (-t) ≤ 1+E) :
    t^2 * moment r m ≤ 8*E := by
  have h := quartet_lower r m hm t
  unfold quartet at h
  linarith only [h,hf,hb]

#print axioms XuGap.WardImbalance.productAt
#print axioms XuGap.WardImbalance.quartet
#print axioms XuGap.WardImbalance.quartet_lower
#print axioms XuGap.WardImbalance.quartet_upper

end XuGap.WardImbalance
