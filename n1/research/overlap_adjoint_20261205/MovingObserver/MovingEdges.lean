import MovingLocal

/-! Regular paths. Costs are paid by the weighted incidence of each edge,
counted with multiplicity. Comparison with the direct transports is made
before summing the roots. -/

noncomputable section
open Finset XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace Matrix
namespace XuGap.MovingObserver
set_option maxHeartbeats 1600000

variable {n m : ℕ} {Ω : Type*} [Fintype Ω]
  (p : Site m → Site n × Ω → ℝ)
  (T : Site m → Site n × Ω → Fibre →ₗᵢ[ℂ] Fibre)

theorem child_cost (x : Fine n) (r : Site m)
    (hr : ∑ a, p r a = 1) (hp : ∀ a, 0 ≤ p r a)
    (z : Fibre) (d : Site n → ℝ) {δ : ℝ}
    (h : ∀ a, p r a ≠ 0 →
      ‖T r a (site a.1 x) - z‖^2 ≤ d a.1 + δ * ‖site a.1 x‖^2) :
    variance p T x r ≤ (∑ a, p r a * d a.1) +
      δ * ∑ a, p r a * ‖site a.1 x‖^2 := by
  apply (root_comparison p T x r hr z).trans
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro a _
  by_cases ht : p r a = 0
  · simp [ht]
  · rw [mul_left_comm δ,← mul_add]
    exact mul_le_mul_of_nonneg_left (h a ht) (hp a)

variable {κ : Type*} [Fintype κ]

theorem edge_cost (I : Finset (Site m)) (x : Fine n)
    (b : ℝ) (hp : ∀ r a, 0 ≤ p r a)
    (hr : ∀ r, ∑ a, p r a = 1)
    (hc : ∀ t, b^4 * (∑ r, ∑ o, p r (t, o)) = 1)
    (C : Site m → Finset (Site n)) (hC : ∀ r ∈ I, ((C r).card : ℝ) = b^4)
    (z : Site m → Site n → Fibre)
    (E : κ → ℝ) (hE : ∀ e, 0 ≤ E e)
    (l : Site m → Site n → Site n → κ → ℝ)
    {δ K : ℝ} (hδ : 0 ≤ δ)
    (hpath : ∀ r ∈ I, ∀ y ∈ C r, ∀ a, p r a ≠ 0 →
      ‖T r a (site a.1 x) - z r y‖^2 ≤
      (∑ e, l r y a.1 e * E e) + δ * ‖site a.1 x‖^2)
    (hload : ∀ e, (∑ r ∈ I, ∑ y ∈ C r, ∑ a, p r a * l r y a.1 e) ≤ K) :
    b^4 * ∑ r ∈ I, variance p T x r ≤ K * (∑ e, E e) + δ * ‖x‖^2 := by
  let D := fun r y t => ∑ e, l r y t e * E e
  have hf (r) (hi : r ∈ I) :
      b^4 * variance p T x r ≤ (∑ y ∈ C r, ∑ a, p r a * D r y a.1) +
        δ * (b^4 * ∑ a, p r a * ‖site a.1 x‖^2) := by
    have h := sum_le_sum fun y hy =>
      child_cost p T x r (hr r) (hp r) (z r y) (D r y) (hpath r hi y hy)
    rw [sum_const, sum_add_distrib,sum_const,nsmul_eq_mul,nsmul_eq_mul,hC r hi,
      mul_left_comm (b^4) δ] at h
    exact h
  rw [mul_sum]
  refine (sum_le_sum hf).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  apply add_le_add
  · unfold D
    simp_rw [mul_sum,← mul_assoc]
    simp_rw [sum_comm (s := univ) (t := (univ : Finset κ))
      (f := fun a : Site n × Ω => fun e => p _ a * l _ _ a.1 e * E e)]
    simp_rw [sum_comm (s := C _) (t := (univ : Finset κ))]
    rw [sum_comm]
    apply sum_le_sum
    intro e _
    simp only [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hload e) (hE e)
  · apply mul_le_mul_of_nonneg_left _ hδ
    rw [site_norm x,← column_identity p b hc (fun t => ‖site t x‖^2)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ I)
      (fun r _ _ => sum_nonneg fun a _ => mul_nonneg (hp r a) (sq_nonneg _))

#print axioms XuGap.MovingObserver.child_cost
#print axioms XuGap.MovingObserver.edge_cost

end XuGap.MovingObserver
