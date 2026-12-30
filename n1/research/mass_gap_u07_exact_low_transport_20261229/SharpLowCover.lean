import XuGap.SharpLowTickets
import XuGap.SharpLowNative

/-!
# Paying for the angle with a site and an edge estimate

No inequality on the normalized Gram, on a hidden vector or on a
singular value is assumed. The traffic and the two energy bounds
are explicit inputs, at the same held history and field.
-/

noncomputable section
open XuGap.Sprint07.Actual XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.SharpLow

variable {n m : ℕ} {A : Type*} [Fintype A]
    (p : Site m → Site n × A → ℝ)
    (T : Site m → Site n × A → Fibre →ₗᵢ[ℂ] Fibre)
    (b : ℝ) (v : Fine n)
    (I J : Type*) [Fintype I] [Fintype J] [DecidableEq J]
    (L C δ : ℝ)

/-- The route and the common reference at the children can depend on
the input vector, while the column and all original weights stay put. -/
structure Cover where
  bad : Site m → Bool
  guard : Site n → ℝ
  edges : J → ℝ
  z : Site m → I → Fibre
  a : Ticket n m I A → Route J Fibre
  card : (Fintype.card I : ℝ) = b^4
  sites_nn : ∀ t, 0 ≤ guard t
  edges_nn : ∀ t, 0 ≤ edges t
  held : ∀ r i, bad r → p r i ≠ 0 → ‖site i.1 v‖^2 ≤ guard i.1
  length : ∀ i, price p bad i ≠ 0 → ((a i).length : ℝ) ≤ L
  visits : ∀ j, traffic (price p bad) a j ≤ C
  increment : ∀ i, price p bad i ≠ 0 → ∀ k,
    ‖(a i).increment k‖^2 ≤ edges ((a i).edge k)
  error : ∀ i, price p bad i ≠ 0 →
    ‖placed T v i - center z i - (a i).total‖^2 ≤ δ^2 * ‖placed T v i‖^2

variable {p T b v I J L C δ}
    (hp : ∀ r i, 0 ≤ p r i) (hr : ∀ r, ∑ i, p r i = 1)
    (hb : ∀ t, b^4 * (∑ r, ∑ o, p r (t,o)) = 1)
    (hL : 0 ≤ L) (M : Cover p T b v I J L C δ)

include hp hr hb hL in
theorem Cover.loss :
    cost p T b v ≤ (∑ t, M.guard t) +
      (2 * L * (C * ∑ j, M.edges j) + 2 * (δ^2 * ‖v‖^2)) := by
  refine (split_cost p T b M.bad v M.guard M.z hp hr hb M.card M.sites_nn M.held).trans ?_
  rw [sum_tickets]
  refine add_le_add le_rfl ?_
  have h := traversal (price p M.bad) M.a M.edges (placed T v) (center M.z)
    (fun i => δ^2 * ‖placed T v i‖^2) L C (price_pos p M.bad hp)
    hL M.edges_nn M.visits M.length M.increment M.error
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mismatch p T b M.bad v hp hb M.card δ) zero_le_two))

include hp hr hb hL in
theorem Cover.estimate (hC : 0 ≤ C) (G H : ℝ)
    (hg : (∑ t, M.guard t) ≤ G * ‖v‖^2) (he : (∑ j, M.edges j) ≤ H * ‖v‖^2) :
    cost p T b v ≤ (G + 2 * L * C * H + 2 * δ^2) * ‖v‖^2 := by
  refine (M.loss hp hr hb hL).trans ?_
  refine (add_le_add hg (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he hC) (by positivity)) (le_refl _))).trans_eq ?_
  ring

#print axioms XuGap.SharpLow.Cover
#print axioms XuGap.SharpLow.Cover.loss
#print axioms XuGap.SharpLow.Cover.estimate

end XuGap.SharpLow
