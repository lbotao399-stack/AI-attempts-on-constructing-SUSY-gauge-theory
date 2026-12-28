import XuGap.CompactProduct

/-!
# Finite matrix formulas at a fixed transfer cutoff
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap


variable {D H : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {E : EnergyPieces D H} {m : ℕ} {C K : ℝ} (A : TimeField E m C)

omit [InnerProductSpace ℂ H] in
theorem finite_low_sum {n : ℕ} {f : ℕ → H} {x : H}
    (ht : Tendsto (fun k => ∑ j ∈ Finset.range k, f j) atTop (𝓝 x))
    (hz : ∀ j, n ≤ j → f j = 0) :
    x = ∑ j ∈ Finset.range n, f j := by
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop n] with k hk
  exact Finset.sum_subset (Finset.range_mono hk) fun j _ hj =>
    hz _ (le_of_not_gt (fun h => hj (Finset.mem_range.mpr h)))

theorem TimeField.finite_right {n : ℕ} (a : EnergyInput E n) (v : H) (f : TimeTest) (j : ℕ) :
    E.piece j (A.smear f (a.includeBand v)) =
    ∑ k ∈ Finset.range n, timeBlock A f j k (E.piece k (a.includeBand v)) := by
  refine finite_low_sum (A.resolve _ _ _) ?_
  intro k hk
  rw [a.outside _ hk,map_zero]

def lowReach (n : ℕ) (K : ℝ) := n + (⌊2*K⌋₊+1)

theorem TimeField.finite_left [CompleteSpace H] (hs : A.Spectral)
    (hk : 0 < K) {j n : ℕ} (hj : j < n) (u : D) :
    E.piece j (A.smear (timeDilate timeLow K) u) =
      ∑ l ∈ Finset.range (lowReach n K), timeBlock A (timeDilate timeLow K) j l
        (E.piece l u) := by
  refine finite_low_sum (A.resolve _ _ _) ?_
  intro l hl
  have h : timeBlock A (timeDilate timeLow K) j l = 0 := by
    apply TimeField.spectral_zero hs
    intro x hx y hy
    rw [timeDilate_freq _ hk,timeLow_freq,timeCut_zero,Complex.ofReal_zero]
    have hj' : (j:ℝ)+1 ≤ n := by exact_mod_cast (hj : j+1 ≤ n)
    have hl' : (n:ℝ) + (↑⌊2*K⌋₊+1) ≤ l := by exact_mod_cast hl
    rw [abs_div,abs_of_pos hk,le_div_iff₀ hk]
    linarith [Nat.lt_floor_add_one (2*K),hx.2,hy.1,neg_le_abs (x-y)]
  change timeBlock A _ _ _ _ = _
  rw [h,ContinuousLinearMap.zero_apply]

#print axioms XuGap.finite_low_sum
#print axioms XuGap.TimeField.finite_right
#print axioms XuGap.TimeField.finite_left

end XuGap
