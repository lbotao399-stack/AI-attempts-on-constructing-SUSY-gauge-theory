import XuGap.Sprint170ConnectedScalar

/-! Removing the same scalar on extended observations. The cost of
multiplication is assumed only on single ordered monomials. -/
noncomputable section
namespace XuGap.Sprint170
open Finset Real XuGap.Sprint103
variable {A I F G : Type*} [CommRing A] [NormedAddCommGroup F]
    [NormedAddCommGroup G] [Module A G]

theorem undo_change (w : I → A) (tags : Finset I) (obs : A →+ F)
    (act : ∀ i ∈ tags, ∀ v : G, ‖w i • v‖ ≤ ‖obs (w i)‖ * ‖v‖) (y : G) :
    ‖undo w tags • y - y‖ ≤ (exp (∑ i ∈ tags, ‖obs (w i)‖) - 1) * ‖y‖ := by
  classical
  induction tags using Finset.induction_on with
  | empty => simp [undo]
  | @insert i tags hi ih =>
    let u := undo w tags • y
    let a := ‖obs (w i)‖
    let r := ∑ k ∈ tags, ‖obs (w k)‖
    have ha : 0 ≤ a := norm_nonneg _
    have h0 := ih (fun k hk => act k (mem_insert_of_mem hk))
    have hu : ‖u‖ ≤ exp r * ‖y‖ := by
      calc
        _ = ‖u - y + y‖ := by rw [sub_add_cancel]
        _ ≤ ‖u-y‖ + ‖y‖ := norm_add_le _ _
        _ ≤ (exp r - 1) * ‖y‖ + ‖y‖ := add_le_add h0 le_rfl
        _ = _ := by ring
    have he : a * exp r + exp r ≤ exp (a + r) := by
      rw [exp_add]
      simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right
        (add_one_le_exp a) (exp_nonneg r)
    rw [show undo w (insert i tags) = (1 - w i) * undo w tags from prod_insert hi,
      mul_smul, sub_smul, one_smul, sub_right_comm, sum_insert hi]
    calc
      _ ≤ ‖u-y‖ + ‖w i • u‖ := norm_sub_le _ _
      _ ≤ (exp r - 1) * ‖y‖ + a * (exp r * ‖y‖) := add_le_add h0
        ((act i (mem_insert_self _ _) u).trans (mul_le_mul_of_nonneg_left hu ha))
      _ = (a * exp r + exp r - 1) * ‖y‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_sub he le_rfl) (norm_nonneg _)

/-- Use the bill from connected_tail. The l1 equality is only within a
single scale, after collecting each monomial. No disjointness of the
underlying label sets across monomials or scales is required. -/
theorem remove_scalar (w : I → A) (tags : Finset I) (obs : A →+ F)
    (act : ∀ i ∈ tags, ∀ v : G, ‖w i • v‖ ≤ ‖obs (w i)‖ * ‖v‖)
    {t N : ℕ} (level : I → ℕ) (placed : ∀ i ∈ tags, level i ∈ Ico t N)
    (u v : ℕ → A)
    (collect : ∀ s ∈ Ico t N, ∑ i ∈ tags with level i = s, w i = u s + v s)
    (l1 : ∀ s ∈ Ico t N, ∑ i ∈ tags with level i = s, ‖obs (w i)‖ =
      ‖obs (∑ i ∈ tags with level i = s, w i)‖)
    (y : G) :
    ‖undo w tags • y - y‖ ≤
      (exp (∑ s ∈ Ico t N, (‖obs (u s)‖ + ‖obs (v s)‖)) - 1) * ‖y‖ := by
  refine (undo_change w tags obs act y).trans (mul_le_mul_of_nonneg_right
    (sub_le_sub (exp_le_exp.mpr ?_) le_rfl) (norm_nonneg _))
  rw [← sum_fiberwise_of_maps_to placed (fun i => ‖obs (w i)‖)]
  apply sum_le_sum
  intro s hs
  rw [l1 s hs, collect s hs, map_add]
  exact norm_add_le _ _

end XuGap.Sprint170
end

#print axioms XuGap.Sprint170.undo_change
#print axioms XuGap.Sprint170.remove_scalar
