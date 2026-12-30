import ScalarCentering.Marks

namespace ScalarCentering

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {X : Box} {N s : ℕ} {R : Levels X N E G}
    {f : Point → E} {C ε W H γ K : ℝ}

noncomputable def headCost (L h C ε W H : ℝ) (s : ℕ) :=
  ∑ t ∈ Finset.range s, price L C ε t * ((W + mesh L h t)^4 * H) / mesh L h t ^ 4

noncomputable def tailCost (L h C ε γ K : ℝ) (s : ℕ) :=
  majorant L h C ε γ K s / (1 - L ^ (1/10 + ε - γ))

theorem coarse_sum (hR : Priced R C ε) (hC : 0 ≤ C) (hs : s ≤ N) (hW : 0 ≤ W)
    (hl : Localized X.side W f) (hv : ∀ x, ‖f x‖ ≤ H) :
    ‖∑ t ∈ Finset.range s, uniform R f t‖ ≤ headCost X.L X.h C ε W H s := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro t ht
  have htN := lt_of_lt_of_le (Finset.mem_range.mp ht) hs
  have hu := hl
  rw [side_at X t] at hu
  exact head_level (mesh_ratio X htN.le) (spacing X t).1
    (price_nonneg (ratio_pos X) hC ε t) (hR t htN) hW hu hv

theorem fine_sum (hR : Priced R C ε) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hp : OnTorus X.side f) (hv : Envelope X f K γ) (hγ : 1/10 + ε < γ) (s : ℕ) :
    ‖∑ t ∈ Finset.Ico s N, fluctuation R f t‖ ≤ tailCost X.L X.h C ε γ K s := by
  apply geometric_tail (ratio_gt X) hC hK hγ
  intro t ht
  have htN := (Finset.mem_Ico.mp ht).2
  have hu := hp
  rw [side_at X t] at hu
  have hB : 0 ≤ K * pace X.L (-γ) t * X.a t ^ 2 :=
    mul_nonneg (mul_nonneg hK (pace_pos (ratio_pos X) _ _).le) (sq_nonneg _)
  apply (tail_level (mesh_ratio X htN.le) (spacing X t).1
    (pace_pos (ratio_pos X) (-9/10) t).le (hR t htN) hu hB (hv t)).trans
  exact price_bound (ratio_gt X) X.hpos X.hle hC hB t le_rfl

/-- The right side uses neither N nor the number p of coarse sites per side,
the coefficient array, the common leading term or any expectation. -/
theorem uniform_difference (hR : Priced R C ε) (hC : 0 ≤ C) (hs : s ≤ N)
    (hW : 0 ≤ W) (hl : Localized X.side W f) (hv : ∀ x, ‖f x‖ ≤ H)
    (hp : OnTorus X.side f) (hK : 0 ≤ K) (he : Envelope X f K γ)
    (hγ : 1/10 + ε < γ) (lead : G) :
    ‖kept R f s lead - translated R f lead‖ ≤
      headCost X.L X.h C ε W H s + tailCost X.L X.h C ε γ K s := by
  rw [mark_split R f hs]
  exact (norm_sub_le _ _).trans (add_le_add (coarse_sum hR hC hs hW hl hv)
    (fine_sum hR hC hK hp he hγ s))

end ScalarCentering

#print axioms ScalarCentering.coarse_sum
#print axioms ScalarCentering.fine_sum
#print axioms ScalarCentering.uniform_difference
