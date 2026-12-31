import TimeForms.Mirror

/-! Fold the moving endpoint into a fixed ordered word. -/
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

theorem fold (R : Renormalization tr) {D : Notes tr} {L : ℝ}
    (hl : tr.side i / 2 = L) (h : fits tr N L)
    (b : box tr i (pushed s w)) (a : box tr i (pushed (s-L) w)) :
    corrAO R i N (front D w s) = corrAO R i N (back D w (L-s)) := by
  have e : pushed L (pushed (-s) (reflW D.θ 0 w)) =
      pushed (L-s) (reflW D.θ 0 w) := by rw [pushed_add,sub_eq_add_neg]
  have f : pushed (-L) (pushed s w) = pushed (-(L-s)) w := by
    rw [pushed_add,show -L+s = -(L-s) by ring]
  have a' := box_neg D a
  rw [show -(s-L) = L-s by ring] at a'
  have y := mirror_half R hl h b (box_neg D b)
  rw [e,f] at y
  rw [front,doubled,pushed_reflect,back]
  exact (y (by rw [neg_sub]; exact a) a').symm

#print axioms TimeForms.fold

end TimeForms
end
