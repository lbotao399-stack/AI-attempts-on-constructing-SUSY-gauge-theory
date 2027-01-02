import OriginalActualMixedPhysicalRowsBudget432
import Mathlib.Analysis.Calculus.Deriv.Mul
/-! Rectangular version of the original ordered split product, for
ell·DF and M·coarse. It retains the exact native splitMarks list
(including multiplicity), not binomial counts or commuted marks. -/
noncomputable section
namespace XuGap.OriginalActualMixedPhysicalRows432
open OriginalActualMixedPhysicalRowsBudget432
open scoped BigOperators
variable {M R S T:Type*} [Fintype S]

def actualRectangularMixedProduct432 (A:List M→R→S→ℝ)(B:List M→S→T→ℝ)
    (l:List M)(i:R)(j:T):ℝ:=
  splitSum (fun p q=>∑s:S,A p i s*B q s j) (splitMarks l)

theorem actualRectangularMixedProductEmpty432 (A:List M→R→S→ℝ)(B:List M→S→T→ℝ)
    (i:R)(j:T):
    actualRectangularMixedProduct432 A B [] i j=∑s:S,A [] i s*B [] s j:=by
  simp [actualRectangularMixedProduct432,splitMarks,splitSum]

theorem actualRectangularMixedProductCurve432 (A:List M→ℝ→R→S→ℝ)
    (B:List M→ℝ→S→T→ℝ)(a:M)(x:ℝ)(l:List M)
    (hA:∀p i s,HasDerivAt (fun t=>A p t i s) (A (a::p) x i s) x)
    (hB:∀p s j,HasDerivAt (fun t=>B p t s j) (B (a::p) x s j) x)
    (i:R)(j:T):
    HasDerivAt (fun t=>actualRectangularMixedProduct432 (fun p=>A p t) (fun p=>B p t) l i j)
      (actualRectangularMixedProduct432 (fun p=>A p x) (fun p=>B p x) (a::l) i j) x:=by
  unfold actualRectangularMixedProduct432
  simp only [←sum_splitSum,splitMarks,splitSum_cons_mark]
  have he:splitSum (fun u v=>(∑ s:S,A (a::u) x i s*B v x s j)+(∑ s:S,A u x i s*B (a::v) x s j)) (splitMarks l)=
      ∑ s:S,splitSum (fun u v=>A (a::u) x i s*B v x s j+A u x i s*B (a::v) x s j) (splitMarks l):=by
    rw [sum_splitSum]
    unfold splitSum
    congr 1
    apply List.map_congr_left
    intro p _
    exact Finset.sum_add_distrib.symm
  rw [he]
  apply HasDerivAt.fun_sum
  intro s _
  exact splitSum_curve (fun p t=>A p t i s) (fun p t=>B p t s j) a x
    (splitMarks l) (fun p _=>hA p.1 i s) (fun p _=>hB p.2 s j)

end XuGap.OriginalActualMixedPhysicalRows432
#print axioms XuGap.OriginalActualMixedPhysicalRows432.actualRectangularMixedProductEmpty432
#print axioms XuGap.OriginalActualMixedPhysicalRows432.actualRectangularMixedProductCurve432
