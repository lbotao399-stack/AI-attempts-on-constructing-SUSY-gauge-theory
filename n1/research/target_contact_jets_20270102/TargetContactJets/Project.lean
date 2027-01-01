import TargetContactJets.Band

/-! Reapplying a smaller order keeps exactly the original coefficients and cannot introduce a new low degree. -/

namespace TargetContactJets
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
open TargetGradedClusters TargetPlaneJets
variable {ι : Type*} {d : ι → ℕ} {m : ℕ}
theorem below {k : ℕ} {P : Chart m → ℂ} (w : RegularFactor k P)
    {h : ℤ} (t : h < (k:ℤ)) (p : Chart m) : jet h P p = 0 := by
  rw [along h w.1]
  have e : P ∘ ray p = fun s => P p * monomial k s := funext fun s => w.2 s p
  rw [e,through]
  refine Finset.sum_eq_zero fun i hi => ?_
  have z : i ≠ k := by rw [Finset.mem_range] at hi; omega
  rw [scalar _ _ (monomial_regular k i)]
  simp [coefficient,monomial_at_zero,z]

theorem cut_twice (u : Data d) (i : ι) (h l : ℤ) (p : Chart (4*d i)) :
    jet h (cut u i l) p = cut u i (min h l) p := by
  unfold cut through
  rw [jet_sum h _ (block u i) (fun k _ => (homogeneous_block u i k).1)]
  symm
  refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega)) ?_ ?_
  · intro k hk
    rw [Finset.mem_sdiff,Finset.mem_range,Finset.mem_range] at hk
    exact below (homogeneous_block u i k) (by omega) p
  · intro k hk
    rw [Finset.mem_range] at hk
    exact (capture (homogeneous_block u i k) (by omega) p).symm

theorem low_part_unchanged (u : Data d) (i : ι) (h : ℤ) (j : ℕ) (p : Chart (4*d i)) :
    jet h (cut u i (h+2*(j:ℤ))) p = cut u i h p := by
  rw [cut_twice,min_eq_left (by omega)]

end
end TargetContactJets

#print axioms TargetContactJets.below
#print axioms TargetContactJets.cut_twice
#print axioms TargetContactJets.low_part_unchanged
