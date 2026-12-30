import XuGap.Sprint110OrderedLimit

/-! The support set may be the full current period. Use the same ordered
filter for the local limits and for spatial tightness. -/
noncomputable section
open Finset Filter Topology

namespace XuGap.Sprint110
variable {α : Type*} [DecidableEq α]

def Tight (X : ℕ × ℕ → Finset α) (a : ℕ × ℕ → α → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Finset α, ∀ᶠ l in ordered, ∑ x ∈ X l \ K, a l x < ε

theorem exchange_iff (X : ℕ × ℕ → Finset α) (a : ℕ × ℕ → α → ℝ)
    (ha : ∀ l x, 0 ≤ a l x) (hl : ∀ x, Tendsto (fun l => a l x) ordered (𝓝 0)) :
    Tendsto (fun l => ∑ x ∈ X l, a l x) ordered (𝓝 0) ↔ Tight X a := by
  constructor
  · intro h ε hε
    refine ⟨∅, ?_⟩
    simpa using h.eventually (gt_mem_nhds hε)
  · intro h
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨K,hK⟩ := h (ε/2) (by linarith)
    have hlim : Tendsto (fun l => ∑ x ∈ K, a l x) ordered (𝓝 (∑ _x ∈ K, (0 : ℝ))) :=
      tendsto_finset_sum K fun x _ => hl x
    rw [sum_const_zero] at hlim
    filter_upwards [hK, hlim.eventually (gt_mem_nhds (by linarith : 0 < ε/2))] with l ht hk
    change (∑ x ∈ K, a l x) < ε/2 at hk
    have hle : ∑ x ∈ X l, a l x ≤ ∑ x ∈ (X l \ K) ∪ K, a l x := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => ha l x)
      intro x hx
      by_cases hmem : x ∈ K
      · exact mem_union.mpr (Or.inr hmem)
      · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hx,hmem⟩))
    rw [sum_union sdiff_disjoint] at hle
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sum_nonneg (fun x _ => ha l x))]
    linarith

theorem tight_majorant (X : ℕ × ℕ → Finset α) (a : ℕ × ℕ → α → ℝ) (b : α → ℝ)
    (hb : Summable b) (hn : ∀ x, 0 ≤ b x)
    (h : ∀ᶠ l in ordered, ∀ x ∈ X l, a l x ≤ b x) : Tight X a := by
  intro ε hε
  obtain ⟨K,hK⟩ := (hb.hasSum.eventually
    (lt_mem_nhds (show (∑' x, b x) - ε < ∑' x, b x by linarith))).exists
  change (∑' x, b x) - ε < ∑ x ∈ K, b x at hK
  refine ⟨K, ?_⟩
  filter_upwards [h] with l hl
  have hu := hb.sum_le_tsum ((X l \ K) ∪ K) (fun x _ => hn x)
  rw [sum_union sdiff_disjoint] at hu
  refine lt_of_le_of_lt (sum_le_sum (fun x hx => hl x (mem_sdiff.mp hx).1)) ?_
  linarith

/-- Weighted absolute exchange, valid even if the simultaneous pointwise
bound only begins after a period-dependent cutoff delay. -/
theorem weighted_exchange (X : ℕ × ℕ → Finset α) (a : ℕ × ℕ → α → ℂ) (w : α → ℝ)
    (hw : Summable w) (hn : ∀ x, 0 ≤ w x)
    (hl : ∀ x, Tendsto (fun l => a l x) ordered (𝓝 0))
    {M : ℝ} (hm : 0 ≤ M) (hb : ∀ᶠ l in ordered, ∀ x ∈ X l, ‖a l x‖ ≤ M) :
    Tendsto (fun l => ∑ x ∈ X l, w x * ‖a l x‖) ordered (𝓝 0) := by
  have hz : ∀ x, Tendsto (fun l => w x * ‖a l x‖) ordered (𝓝 0) := by
    intro x
    simpa using ((hl x).norm.const_mul (w x))
  apply (exchange_iff X (fun l x => w x * ‖a l x‖)
    (fun _ x => mul_nonneg (hn x) (norm_nonneg _)) hz).mpr
  refine tight_majorant X _ (fun x => w x * M) (hw.mul_right M)
    (fun x => mul_nonneg (hn x) hm) ?_
  filter_upwards [hb] with l h x hx
  exact mul_le_mul_of_nonneg_left (h x hx) (hn x)

end XuGap.Sprint110

#print axioms XuGap.Sprint110.exchange_iff
#print axioms XuGap.Sprint110.tight_majorant
#print axioms XuGap.Sprint110.weighted_exchange
