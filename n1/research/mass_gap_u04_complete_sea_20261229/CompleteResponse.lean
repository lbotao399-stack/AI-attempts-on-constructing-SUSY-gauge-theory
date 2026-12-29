import XuGap.RetainedPositive
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Differentiating an undivided positive insertion

There is one term for each occurrence, also when the arguments
are linearly dependent or a compulsory pair is repeated. The
polynomial and its derivative exist on both sides of zero.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable {n : ℕ} (W : Ket (Slot n))
    (p : List (Line n)) (a : Bra (Slot n)) (m : ℝ)

def response := (p.map fun x => (W (x.put a)).re).sum

theorem origin_derivative :
    HasDerivAt (fun t : ℝ => (W (insertions ((t-m : ℝ) : ℂ) p a)).re)
      (response W p a) m := by
  induction p generalizing a with
  | nil =>
    exact hasDerivAt_const m (W a).re
  | cons x xs ih =>
    have h := (ih a).add (((hasDerivAt_id' m).sub_const m).mul (ih (x.put a)))
    simp only [sub_self,Complex.ofReal_zero,at_zero,one_mul,zero_mul,add_zero] at h
    rw [response,List.map_cons,List.sum_cons,add_comm]
    simp only [step,map_add,map_smul,smul_eq_mul,Complex.add_re,Complex.re_ofReal_mul]
    simpa only [insertions_put,response] using h

theorem insertion_derivative :
    HasDerivAt (fun t : ℝ => (W (insertions (t : ℂ) p a)).re)
      (response (W.comp (insertions (m:ℂ) p)) p a) m := by
  have h := origin_derivative (W.comp (insertions (m:ℂ) p)) p a m
  simp only [LinearMap.comp_apply,insertions_add,Complex.ofReal_sub,add_sub_cancel] at h
  exact h

#print axioms XuGap.OriginalMeasure.Occupied.Mass.response
#print axioms XuGap.OriginalMeasure.Occupied.Mass.origin_derivative
#print axioms XuGap.OriginalMeasure.Occupied.Mass.insertion_derivative

end XuGap.OriginalMeasure.Occupied.Mass
