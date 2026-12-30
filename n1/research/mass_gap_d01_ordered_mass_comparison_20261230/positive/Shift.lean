import PositiveMass.Centred

/-! Changing the ordered scalar to follow the actual one-point shift. -/
noncomputable section
namespace PositiveMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact LatticeDag.Ordered
variable {tr : Trajectory} {R : Renormalization tr} {D : Notes tr} {i N n B k : ℕ}
variable {z : ℕ → ℕ → Label → Test → ℂ} {w : Word} {η : ℝ}
open OrderedMass
variable {y : Subtraction} {d K : ℝ}

def follow (X : Notes tr) : Subtraction := fun i N V f =>
  LatticeDag.Ordered.meanO (carry X) i N V f - wordO X.R X.z i N [(V,f)]

theorem ordered_delta (X : Notes tr) (i N : ℕ) (p : Mark) :
    delta (follow X) X.z i N p =
      orderedReading X i N (tr.m i N) [p] - orderedReading X i N 0 [p] := by
  rw [ordered_m, ordered_0, order_single]
  unfold delta follow
  exact sub_right_comm _ _ _

theorem operator_change (R : Renormalization tr) (y z : Subtraction) (i N : ℕ) :
    displaced (operator R z i N) (delta y z i N) = operator R y i N := by
  funext p U
  simp only [displaced, delta, operator, Pi.sub_apply, Pi.smul_apply, Pi.one_apply,
    Algebra.algebraMap_eq_smul_one, sub_smul]
  abel

theorem operator_value (R : Renormalization tr) (z : Subtraction) (i N : ℕ) (w : Word) :
    wordO R z i N w = baseWord (tr.β i N) (tr.m i N) (operator R z i N) w :=
  product_expect R z i N w

theorem ordered_change (hd : 0 ≤ d) (he : ∀ p ∈ w, ‖delta y z i N p‖ ≤ d)
    (hs : ∀ t : Word, t.Sublist w → t.length < w.length → ‖wordO R z i N t‖ ≤ K) :
    ‖wordO R y i N w - wordO R z i N w‖ ≤ price w.length K d := by
  have h := perturb (tr.β i N) (tr.m i N) (operator_good R z i N) (K := K) hd
    (delta y z i N) w [] (by
      intro t ht hl
      rw [List.nil_append, ← operator_value]
      exact hs t ht hl) he
  rw [operator_value, operator_value]
  simpa only [hybrid, List.map_nil, List.prod_nil, one_mul, operator_change,
    List.nil_append, baseWord] using h

#print axioms PositiveMass.follow
#print axioms PositiveMass.ordered_delta
#print axioms PositiveMass.operator_change
#print axioms PositiveMass.operator_value
#print axioms PositiveMass.ordered_change

end PositiveMass
end
