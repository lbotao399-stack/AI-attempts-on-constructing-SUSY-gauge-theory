import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Field.Basic

/-! Algebra behind the short-loop orbit chart. No claim to formalize the
Haar tube estimate, Gibbs score continuity or the physical continuum bound. -/
namespace NeutralShortLoops105

/-- Trace of the product of the coordinate cross-product matrices. -/
theorem adjointHatTrace (a b c d e f : ℝ) :
    ((-c)*f + b*(-e)) + (c*(-f) + (-a)*d) + ((-b)*e + a*(-d))
      = -2*(a*d + b*e + c*f) := by ring

/-- Cross product / Gram identity of the two rooted curvature vectors. -/
theorem twoColumnGram (a b c d e f : ℝ) :
    (a*a + b*b + c*c)*(d*d + e*e + f*f) - (a*d+b*e+c*f)^2 =
      (b*f-c*e)^2 + (c*d-a*f)^2 + (a*e-b*d)^2 := by ring

/-- The moving frame is oriented, even when close to collinear. -/
theorem movingFrameDet (a b c d e f : ℝ) :
    a*(e*(a*e-b*d) - f*(c*d-a*f)) -
    d*(b*(a*e-b*d) - c*(c*d-a*f)) +
    (b*f-c*e)*(b*f-c*e) =
      (b*f-c*e)^2+(c*d-a*f)^2+(a*e-b*d)^2 := by ring

/-- Exact telescoping responsible for two inverse-Gram losses. -/
theorem tripleTelescope (a b c d e f : ℝ) :
    a*b*c - d*e*f = (a-d)*b*c + d*(b-e)*c + d*e*(c-f) := by ring

/-- Transfer nested minimum risks without taking a square root of TV. -/
theorem changeTwoRisks (rgW rgY rnW rnY E D : ℝ)
    (h1 : rnW ≤ rgW + E) (h2 : rgY ≤ rnY + E)
    (h3 : rgW-rgY ≤ D) : rnW-rnY ≤ D+2*E := by linarith

#print axioms adjointHatTrace
#print axioms twoColumnGram
#print axioms movingFrameDet
#print axioms tripleTelescope
#print axioms changeTwoRisks
end NeutralShortLoops105
