import TimeForms.GridTime

/-! Exact equality with the two blocks exchanged at half a period. -/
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

theorem half_move (R : Renormalization tr) {L : ℝ} (hl : tr.side i / 2 = L)
    (h : fits tr N L) (a : box tr i u) (b : box tr i v)
    (a' : box tr i (pushed L u)) (b' : box tr i (pushed (-L) v)) :
    corrAO R i N (pushed L u ++ pushed (-L) v) = corrAO R i N (v ++ u) := by
  obtain ⟨d,hd⟩ := fits_neg h
  have e : tr.a N * ((d + tr.size i N : ℤ) : ℝ) = L := by
    have ht : (tr.size i N : ℝ) * tr.a N = tr.side i := tr.lattice_side i N
    push_cast
    linarith
  have q := shifted_seam R N d a b
  rw [vec_ray,vec_ray,e,hd] at q
  exact q a' b'

theorem box_append (a : box tr i u) (b : box tr i v) : box tr i (u ++ v) :=
  fun p hp => (List.mem_append.mp hp).elim (a p) (b p)

theorem box_refl (D : Notes tr) (a : box tr i w) : box tr i (reflW D.θ 0 w) := by
  intro p hp x hx μ
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hp)
  have e := a q hq _ (reflT_supp hx) μ
  rw [flip_apply] at e
  split at e <;> simpa using e

theorem box_neg (D : Notes tr) {s : ℝ} (a : box tr i (pushed s w)) :
    box tr i (pushed (-s) (reflW D.θ 0 w)) := by
  rw [← pushed_reflect]
  exact box_refl D a

#print axioms TimeForms.half_move
#print axioms TimeForms.box_append
#print axioms TimeForms.box_refl
#print axioms TimeForms.box_neg

end TimeForms
end
