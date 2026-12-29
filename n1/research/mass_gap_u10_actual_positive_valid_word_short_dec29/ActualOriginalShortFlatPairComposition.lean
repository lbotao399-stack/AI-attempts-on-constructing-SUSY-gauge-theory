import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace XuGap
noncomputable section
open scoped BigOperators
/-- Actual projected (M−P) and curl covariance pair identity supplied
edgewise by original Phase(2) / Window(3). Expanding every exact
matching over the subsets of edges contracted at this RG step proves
flat functional composition on the fixed odd two/four source.
Original fermion sign remains outside as the sign of the same matching. -/
theorem actualShortFlatPairComposition {Match Edge:Type} [DecidableEq Edge]
    (roster:Finset Match) (edges:Match→Finset Edge) (sgn:Match→ℂ)
    (next step openImage:Match→Edge→ℂ)
    (hPair:∀ m∈roster,∀ e∈edges m,next m e=step m e+openImage m e):
    ∑ m∈roster,sgn m*(∏ e∈edges m,next m e)=
      ∑ m∈roster,sgn m*(∑ t∈(edges m).powerset,
        (∏ e∈t,step m e)*(∏ e∈(edges m)\t,openImage m e)):=by
  apply Finset.sum_congr rfl
  intro m hm
  congr 1
  rw [←Finset.prod_add]
  exact Finset.prod_congr rfl (hPair m hm)
#print axioms actualShortFlatPairComposition
end
end XuGap
