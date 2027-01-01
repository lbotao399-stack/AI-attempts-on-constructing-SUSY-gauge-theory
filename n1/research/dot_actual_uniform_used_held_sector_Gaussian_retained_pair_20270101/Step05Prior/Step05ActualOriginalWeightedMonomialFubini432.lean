import Step05ActualOriginalScalarTaylorOperations432
import Step05ActualOriginalEllCoefficientMass432

noncomputable section
set_option autoImplicit false
namespace Step17Source.Occupied.Marked
open scoped BigOperators NNReal ENNReal
variable {Q Z:Type} [Fintype Q]

def rawTopWeightedMonomialValue432(f:Q→Z→ℝ→ℝ)(b:Q→Z→ℝ)(w:ℝ):ℝ:=
  ∑'p:Q×Z,b p.1 p.2*f p.1 p.2 w

def rawTopWeightedMonomialCoefficient432(c:Q→Z→ℕ→ℝ)(b:Q→Z→ℝ)(k:ℕ):ℝ:=
  ∑'z:Z,∑q:Q,b q z*c q z k

theorem rawTopWeightedMonomialFubini432(f:Q→Z→ℝ→ℝ)(c:Q→Z→ℕ→ℝ)(b:Q→Z→ℝ)(w:ℝ)
    (ha:Summable (fun zk:(Q×Z)×ℕ=>‖b zk.1.1 zk.1.2*w^zk.2*c zk.1.1 zk.1.2 zk.2‖))
    (hs:∀p:Q×Z,HasSum (fun k=>w^k*c p.1 p.2 k) (f p.1 p.2 w)):
    rawTopWeightedMonomialValue432 f b w=∑'k:ℕ,w^k*rawTopWeightedMonomialCoefficient432 c b k:=by
  let F:=fun (p:Q×Z) (k:ℕ)=>b p.1 p.2*w^k*c p.1 p.2 k
  have ha':Summable (Function.uncurry F):=ha.of_norm
  calc
    _=∑'p:Q×Z, ∑'k:ℕ,F p k:=by
      apply tsum_congr
      intro p
      have hh:=((hs p).mul_left (b p.1 p.2))
      simpa [F,mul_assoc] using hh.tsum_eq.symm
    _=∑'k:ℕ,∑'p:Q×Z,F p k:=(Summable.tsum_comm ha').symm
    _=_:=by
      apply tsum_congr
      intro k
      exact rawTopOriginalFinitePlaneSeries432 b c w ha k

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopWeightedMonomialFubini432
