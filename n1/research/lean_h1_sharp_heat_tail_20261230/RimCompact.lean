import RimClaim

/-!
# Bounded energy support gives all polynomial moments
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.SlowEdge
variable {T : Theory}

theorem moments {ν : Measure ℝ} {u : ℝ} (b : ∀ᵐ x ∂ν, x ≤ u) :
    Realization.Moments ν := by
  obtain ⟨N,hN⟩ := exists_nat_gt u
  intro p
  let f (j : ℕ) := ((1+(j:ℝ))^p)^2 * (ν (Realization.bin j)).toReal
  refine ⟨∑ j ∈ Finset.range (N+1), f j, fun n => ?_⟩
  change (∑ j ∈ Finset.range n, f j) ≤ _
  rcases le_total n (N+1) with h|h
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (by intros;unfold f;positivity)
  · refine le_of_eq (Finset.sum_subset (Finset.range_mono h) ?_).symm
    intro j _ hj
    have g : N < j := Nat.lt_of_succ_le (not_lt.mp (fun l => hj (Finset.mem_range.mpr l)))
    have l : ν (Realization.bin j) = 0 := by
      rw [measure_zero_iff_ae_nmem]
      filter_upwards [b] with x hx hjx
      have n : j ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) g)
      exact (not_lt.mpr hx) (hN.trans ((Nat.cast_lt.mpr g).trans (hjx.1.resolve_left n)))
    simp [f,l]

#print axioms GoT.SlowEdge.moments
end GoT.SlowEdge
