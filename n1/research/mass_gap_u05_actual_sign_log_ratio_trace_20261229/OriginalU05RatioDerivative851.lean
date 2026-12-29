import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
namespace XuGap.NativeSchwartz
theorem originalU05RatioDerivative851
    (D P : ℝ → ℝ) (x β C PA PP : ℝ) (hD : D x ≠ 0)
    (hdD : HasDerivAt D ((-β*PA+C)*D x) x)
    (hdP : HasDerivAt P ((-β*PP+C)*P x) x) :
    HasDerivAt (fun y => P y/D y) (-β*((P x/D x)*PP-(P x/D x)*PA)) x := by
  convert hdP.div hdD hD using 1
  field_simp
  ring
theorem originalU05RatioTraceLog851
    (r : ℝ → ℝ) (x κ V e : ℝ) (hr : 0 < r x) (hV : V ≠ 0)
    (hd : HasDerivAt r (-4*κ*V*e*r x) x) :
    HasDerivAt (fun y => -(Real.log (r y))/V) (4*κ*e) x := by
  have hh := (hd.log hr.ne').neg.div_const V
  convert hh using 1
  field_simp
  ring
#print axioms originalU05RatioDerivative851
#print axioms originalU05RatioTraceLog851
end XuGap.NativeSchwartz
