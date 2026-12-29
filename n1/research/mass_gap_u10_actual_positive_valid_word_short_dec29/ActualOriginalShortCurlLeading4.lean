import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
namespace XuGap
/-- True four-dimensional leading lattice exterior derivative
symbol on a 1-form, plus longitudinal gradient divergence term.
Euclidean principal Maxwell metric is normalized to one. -/
theorem actualShortCurlLeading4 (p v:Fin 4→ℝ):
    (p 0*v 1-p 1*v 0)^2+(p 0*v 2-p 2*v 0)^2+(p 0*v 3-p 3*v 0)^2+
    (p 1*v 2-p 2*v 1)^2+(p 1*v 3-p 3*v 1)^2+(p 2*v 3-p 3*v 2)^2+
    (p 0*v 0+p 1*v 1+p 2*v 2+p 3*v 3)^2=
      (p 0^2+p 1^2+p 2^2+p 3^2)*(v 0^2+v 1^2+v 2^2+v 3^2):=by ring
#print axioms actualShortCurlLeading4
end XuGap
