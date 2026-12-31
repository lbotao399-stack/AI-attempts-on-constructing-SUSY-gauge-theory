import BoundaryWords.Spectrum

/-! Regroup a zero-diagonal symmetric square by positive offset without infinite rearrangement. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1SignScalarU01
open ThermalWords Finset
variable {d i j k l : ℕ} {B : ℝ}

def tiers (f : ℕ → ℕ → ℝ) (d : ℕ) :=
  ∑ j ∈ range d, ∑ i ∈ range (d-j), f (j+1+i) i

theorem tiers_succ (f : ℕ → ℕ → ℝ) (d : ℕ) :
    tiers f (d+1) = tiers f d + ∑ i ∈ range (d+1), f (d+1) i := by
  rw [← sum_range_reflect (f (d+1))]
  unfold tiers
  rw [sum_range_succ _ d,sum_range_succ _ d,← add_assoc]
  congr 1
  · rw [← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [show d+1-j=d-j+1 by omega,sum_range_succ,
      show j+1+(d-j)=d+1 by omega,show d+1-1-j=d-j by omega]
  · simp

theorem symmetric_tiers {f : ℕ → ℕ → ℝ} (hs : ∀ i j, f i j = f j i)
    (h0 : ∀ i, f i i = 0) (d : ℕ) :
    (∑ i ∈ range (d+1), ∑ j ∈ range (d+1), f i j) = 2 * tiers f d := by
  induction d with
  | zero => simp [tiers,h0]
  | succ d ih =>
    rw [tiers_succ,sum_range_succ]
    simp_rw [sum_range_succ _ (d+1),sum_add_distrib,ih,h0,add_zero]
    rw [show (∑ x ∈ range (d+1), f x (d+1)) =
      ∑ x ∈ range (d+1), f (d+1) x from sum_congr rfl fun x _ => hs _ _]
    ring

#print axioms BoundaryWords.tiers
#print axioms BoundaryWords.tiers_succ
#print axioms BoundaryWords.symmetric_tiers

end BoundaryWords
end
