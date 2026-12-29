import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic
namespace XuGap
noncomputable section
open scoped BigOperators
variable {ι:Type} [Fintype ι]
/-- Envelope uses only actual retained whitened coordinate roster, including
one deterministic unit. No weakening of all Gaussian precisions. -/
theorem actualOriginalShortNoiseEnvelope (z:ι→ℝ) (k:ℕ):
    (1+∑ i,(z i)^2)^(k+1)≤
       ((Fintype.card ι:ℝ)+1)^k*(1+∑ i,(z i)^(2*(k+1))):=by
  let f:Option ι→ℝ:=fun i=>i.elim 1 (fun j=>(z j)^2)
  have h:=pow_sum_le_card_mul_sum_pow (s:=Finset.univ) (f:=f)
    (fun i _=>by cases i <;> simp [f,sq_nonneg]) k
  simpa [f,Fintype.sum_option,Fintype.card_option,pow_mul,add_comm] using h
#print axioms actualOriginalShortNoiseEnvelope
end
end XuGap
