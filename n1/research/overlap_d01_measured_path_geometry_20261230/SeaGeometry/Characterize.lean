import SeaGeometry.Monotone

/-! Equality of travel length and periodic distance forces a monotone lift. Subpaths of any shortest path inherit a usable axis certificate. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaGeometry

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem arc_bound (i j : Fin n) : 2*arc i j ≤ n := by
  unfold arc delta
  omega

theorem arc_net (i j : Fin n) (a b : ℕ)
    (he : j + (b : Fin n) = i + (a : Fin n)) (h : b ≤ a) : arc i j ≤ a-b := by
  by_cases hl : a-b ≤ n
  · have hj : j = i + ((a-b : ℕ) : Fin n) := by
      exact add_right_cancel (show j + (b:Fin n) = i + ((a-b : ℕ):Fin n) + b by
        rw [he,add_assoc,← Nat.cast_add,Nat.sub_add_cancel h])
    rw [hj,arc_shift _ _ hl]
    exact min_le_left _ _
  · have := arc_bound i j
    omega

variable {x y : Site n}

theorem arc_cost (p : Walk x y) (μ : Fin 4) :
    arc (coord x μ) (coord y μ) + 2*min (travel μ p true) (travel μ p false)
      ≤ travel μ p true + travel μ p false := by
  rcases le_total (travel μ p false) (travel μ p true) with h|h
  · have := arc_net _ _ _ _ (motion p μ) h
    omega
  · rw [arc_flip]
    have := arc_net _ _ _ _ (motion p μ).symm h
    omega

theorem shortest_monotone {p : Walk x y} (h : shortest p) : monotone p := by
  have e : (∑ μ : Fin 4, (travel μ p true + travel μ p false)) = taxi x y :=
    (length_sum p).symm.trans h
  have hi (μ : Fin 4) := arc_cost p μ
  intro μ
  have he : arc (coord x μ) (coord y μ) = travel μ p true + travel μ p false := by
    by_contra hn
    have hl : taxi x y < taxi x y :=
      lt_of_lt_of_eq (Finset.sum_lt_sum
        (fun ν _ => by have := hi ν; omega)
        ⟨μ,Finset.mem_univ _,by have := hi μ; omega⟩) e
    exact lt_irrefl _ hl
  have := arc_bound (coord x μ) (coord y μ)
  have hm := hi μ
  omega

theorem shortest_iff (p : Walk x y) : shortest p ↔ monotone p :=
  ⟨shortest_monotone,monotone_shortest⟩

#print axioms XuGap.SeaGeometry.arc_bound
#print axioms XuGap.SeaGeometry.arc_net
#print axioms XuGap.SeaGeometry.arc_cost
#print axioms XuGap.SeaGeometry.shortest_monotone
#print axioms XuGap.SeaGeometry.shortest_iff

end XuGap.SeaGeometry
