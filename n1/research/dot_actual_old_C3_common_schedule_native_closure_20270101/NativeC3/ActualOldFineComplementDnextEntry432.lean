import ActualOldNativeTUniformOldHistory432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
theorem actualOldFineComplementDnextEntry432 (r:ℕ)(p:HistMomentum)
    (Q:ℝ)(hQ:0≤Q)(h:∀i,‖histQ p i‖≤Q)(I:HistFace (r+1))(J:HistFace r):
    ‖histDnext r p I J‖≤4*Q:=by
  classical
  have hcard:I.val.card≤4:=by simpa using Finset.card_le_univ I.val
  unfold histDnext
  calc
    _≤∑a∈I.val,‖if I.val.erase a=J.val then
      (-1:ℂ)^((I.val.filter (fun b=>b<a)).card)*histQ p a else 0‖:=norm_sum_le _ _
    _≤∑a∈I.val,Q:=by
      apply Finset.sum_le_sum
      intro a _
      split
      · simpa [norm_mul,norm_pow] using h a
      · simpa using hQ
    _≤_:=by
      rw [Finset.sum_const,nsmul_eq_mul]
      change (I.val.card:ℝ)*Q≤4*Q
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hQ
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFineComplementDnextEntry432
