import XuGap.MatrixCharge

/-!
# Graded variation of the finite transfer product

One common cutoff contains every intermediate interval. This cutoff
may tend to infinity with the transfer radius.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {e : GapScale} {Q R : ℝ → H →L[ℂ] H}
    {D F : ℝ → H →L[ℂ] H} {p q : Bool}

variable (a : BandFamily S Q) {b d : ℝ}

variable [CompleteSpace H]

include a in
theorem BandFamily.low (e : GapScale) (p q : Bool) (n : ℕ) (K : ℝ)
    (h : (1+↑(n+lowReach n K:ℕ))*e ≤ d) :
    bandAct (Q d) (p ^^ q) (lowPair S e D F n K) =
      lowPair S e (chargedSlice e Q p D) F n K +
        (if p then -lowPair S e D (chargedSlice e Q q F) n K
          else lowPair S e D (chargedSlice e Q q F) n K) := by
  have ht := lt_of_lt_of_le (mul_pos (by positivity) e.property.1) h
  have he (j l : ℕ) (hj : j ∈ Finset.range n) (hl : l ∈ Finset.range (lowReach n K)) :
      (1+↑(j+l:ℕ))*e ≤ d := by
    rw [Finset.mem_range] at hj hl
    refine le_trans (mul_le_mul_of_nonneg_right ?_ e.property.1.le) h
    exact add_le_add le_rfl (Nat.cast_le.mpr (by omega))
  unfold lowPair
  simp only [map_sum]
  cases p <;> simp only [Bool.false_eq_true,if_false,if_true,← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib] <;>
    refine Finset.sum_congr rfl (fun j hj => Finset.sum_congr rfl fun l hl => ?_)
  all_goals
    rw [bandAct_product,a.matrix e _ _ _ _ (he j l hj hl)]
    simp only [map_sum,bandAct_right (a.band e ht _),Bool.false_eq_true,
      if_true,if_false,neg_mul]
    have hh : (∑ k ∈ Finset.range n,
        bandAct (Q d) q (lowMatrix S e F (timeDilate timeLow K) l k) *
          (S.rescale e).resolution.band k) =
        ∑ k ∈ Finset.range n,
          lowMatrix S e (chargedSlice e Q q F) (timeDilate timeLow K) l k *
            (S.rescale e).resolution.band k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [a.matrix e _ _ _ _ (by rw [Nat.add_comm l]; exact he k l hk hl)]
    rw [hh]

#print axioms XuGap.BandFamily.low

end XuGap
