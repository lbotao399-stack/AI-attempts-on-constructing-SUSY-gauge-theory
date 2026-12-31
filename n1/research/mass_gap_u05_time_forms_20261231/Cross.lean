import TimeForms.Fold

/-! A common translation identifies each mixed entry with the middle diagonal. -/
noncomputable section
namespace TimeForms
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact
open LatticeDag.Exchange PairedWords BoundaryWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}
open LatticeDag.Symmetry LatticeDag.OneMap
variable {R : Renormalization tr} {y : ℕ → ℕ → Label → Test → ℂ}
variable {u v : Word} {p c : ℕ → ℕ} {B : ℕ → Schwinger} {S : Schwinger}
variable {G : Set Label}
open MassBridge
variable {o : FieldNodes.Ops} {P : FieldNodes.Points}
variable {σ : Trajectory} {T : Renormalization σ} {s t M : ℝ}

def cross (D : Notes tr) (w : Word) (s t : ℝ) :=
  doubled D 0 (pushed s w) (pushed t w)

theorem push_cross (D : Notes tr) (w : Word) (s t d : ℝ) :
    pushed d (cross D w s t) = cross D w (s-d) (t+d) := by
  simp only [cross,doubled,pushed_append,pushed_reflect,pushed_add]
  rw [show d + -s = -(s-d) by ring, add_comm d t]

theorem box_cross (D : Notes tr) (a : box tr i (pushed s w))
    (b : box tr i (pushed t w)) :
    box tr i (cross D w s t) := box_append (box_refl D a) b

theorem middle (R : Renormalization tr) (D : Notes tr) {d : ℝ} (h : fits tr N d)
    (a : box tr i (pushed (s-d) w)) (b : box tr i (pushed s w)) (e : box tr i (pushed (s+d) w)) :
    corrAO R i N (cross D w (s-d) (s+d)) = corrAO R i N (front D w s) ∧
    corrAO R i N (cross D w (s+d) (s-d)) = corrAO R i N (front D w s) := by
  have x := move_corr R h (box_cross D b b)
  have y := move_corr R (fits_neg h) (box_cross D b b)
  rw [push_cross] at x
  rw [push_cross,sub_neg_eq_add,← sub_eq_add_neg] at y
  exact ⟨x (box_cross D a e),y (box_cross D e a)⟩

#print axioms TimeForms.cross
#print axioms TimeForms.push_cross
#print axioms TimeForms.box_cross
#print axioms TimeForms.middle

end TimeForms
end
