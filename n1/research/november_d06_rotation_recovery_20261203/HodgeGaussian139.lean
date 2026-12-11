import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
namespace D06HodgeGaussian139
/-- Sum of four anisotropic nearest-neighbour stiffnesses. -/
theorem traceQuadratic (x y z w : ℝ) : let s:=x+y+z+w
    (s+x)+(s+y)+(s+z)+(s+w)=5*s := by dsimp; ring
/-- Second spectral Taylor coefficient retains the hypercubic fourth harmonic. -/
theorem traceQuartic (x y z w : ℝ) : let s:=x+y+z+w
    (s+x)^2+(s+y)^2+(s+z)^2+(s+w)^2 =
      6*s^2 + x^2+y^2+z^2+w^2 := by dsimp; ring
/-- The angular test on a coordinate and bisector direction distinguishes
the sum of fourth-coordinate moments, at identical Euclidean norm. -/
theorem bisectorMoment (s : ℝ) (h : s^2=1/2) : 1-(s^4+s^4)=1/2 := by
  calc 1-(s^4+s^4) = 1-((s^2)^2+(s^2)^2) := by ring
       _ = 1/2 := by rw [h]; norm_num
#print axioms traceQuadratic
#print axioms traceQuartic
#print axioms bisectorMoment
end D06HodgeGaussian139
