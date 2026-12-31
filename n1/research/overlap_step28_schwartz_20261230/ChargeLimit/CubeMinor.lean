import ChargeLimit.CubeInput
import ChargeLimit.CubeOutput

/-! The signed pair permutation equals the literal minor of the
four-dimensional coordinate matrix used in the source calculation. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Cube
variable {i j r s μ : Fin 4} {c : Bool}
variable {A B : Kernel}

lemma pair_ne (p : Pair) (h : s ≤ r) : p.val ≠ (r,s) := by
  intro e
  have k := p.property
  rw [e] at k
  exact h.not_gt k

lemma entry_eq (p : Pair) (r s : Fin 4) : entry p r s =
    (if p.val = (r,s) then 1 else 0) - (if p.val = (s,r) then 1 else 0) := by
  rcases lt_trichotomy r s with h|rfl|h
  · rw [entry,liftPair_lt _ h,if_neg (pair_ne p h.le),sub_zero]
    simp only [Subtype.ext_iff,eq_comm (a:=(r,s))]
  · simp [entry,liftPair]
  rw [entry,liftPair_opp _ s r,liftPair_lt _ h,if_neg (pair_ne p h.le),zero_sub]
  simp only [Subtype.ext_iff,eq_comm (a:=(s,r))]

lemma R_product (i j r s : Fin 4) (p : Pair) :
    R i j p.val.1 r * R i j p.val.2 s =
      twoSign i r s *
        (if p.val = (Equiv.swap i j r,Equiv.swap i j s) then 1 else 0) := by
  simp only [R,Prod.ext_iff,ite_mul,mul_ite,mul_one,zero_mul,mul_zero,twoSign]
  split_ifs <;> first | rfl | contradiction | tauto

theorem exterior_minor (i j : Fin 4) (p q : Pair) :
    exterior i j p q =
      R i j p.val.1 q.val.1 * R i j p.val.2 q.val.2 -
        R i j p.val.1 q.val.2 * R i j p.val.2 q.val.1 := by
  rw [R_product _ _ _ _ p,R_product _ _ _ _ p,exterior,entry_eq,mul_sub,
    show twoSign i q.val.2 q.val.1 = twoSign i q.val.1 q.val.2 from mul_comm _ _]

end ChargeLimit.Cube
