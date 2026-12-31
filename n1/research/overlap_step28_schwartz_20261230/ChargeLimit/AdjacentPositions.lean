import ChargeLimit.MomentKernel

/-! Identify two consecutive positions of an arbitrary word in
the tuple convention, before and after swapping them. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Rotation
open Physical Tubes

theorem adjacent_positions (u v : Word) (p q : Paper.Field × Test) :
    ∃ (k : ℕ) (w : Fin k → Paper.Field × Test) (i j : Fin k), i.val+1 = j.val ∧
      w i = p ∧ w j = q ∧ List.ofFn w = u ++ p::q::v ∧
      List.ofFn (w ∘ Equiv.swap i j) = u ++ q::p::v := by
  induction u with
  | nil =>
    refine ⟨v.length+2,vecCons p (vecCons q v.get),0,1,by simp,by simp,by simp,?_,?_⟩
    · simp [List.ofFn_succ]
    rw [cons_cons_comp_swap_zero_one]
    simp [List.ofFn_succ]
  | cons e u ih =>
    obtain ⟨k,w,i,j,ha,hi,hj,hv,hs⟩ := ih
    refine ⟨k+1,vecCons e w,i.succ,j.succ,by simpa,by simpa,by simpa,?_,?_⟩
    · simp [List.ofFn_succ,hv]
    rw [← cons_swap]
    simp [List.ofFn_succ]
    exact hs

end ChargeLimit.Rotation
