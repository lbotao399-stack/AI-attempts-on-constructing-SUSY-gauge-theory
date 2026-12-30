import XuGap.TransportBare

/-! One common scalar for the unaltered four-dimensional gauge product. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01 XuGap.OriginalMeasure
variable {n : ℕ} [NeZero n]

def common (n : ℕ) (β : ℝ) :=
  ∏ _x : Site n, ∏ i : Fin 4, ∏ j : Fin 4, if i < j then rowConstant β else 1

def displayed (β c : ℝ) (U : Config n) :=
  ∏ x : Site n, ∏ i : Fin 4, ∏ j : Fin 4,
    if i < j then wilsonRow β c (plaquette U x i j) else 1

theorem common_pos (n : ℕ) (β : ℝ) : 0 < common n β := by
  unfold common
  refine Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => ?_
  split
  · exact rowConstant_pos _
  exact one_pos

theorem literal_product (β c : ℝ) (U : Config n) :
    gaugeDensity β U = common n β * displayed β c U := by
  unfold gaugeDensity common displayed
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro x _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : i < j
  · simp only [if_pos h]
    exact plaquette_row β c U x i j
  simp [h]

#print axioms XuGap.LocalIndex.common
#print axioms XuGap.LocalIndex.displayed
#print axioms XuGap.LocalIndex.common_pos
#print axioms XuGap.LocalIndex.literal_product

end XuGap.LocalIndex
end
