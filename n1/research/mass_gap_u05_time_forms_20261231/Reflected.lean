import TimeForms.Collar

/-! Ordered reflections and reading the opposite endpoint back in the center. -/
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

theorem reflect_ordered (D : Notes tr) (h : FieldNodes.Ordered w) :
    FieldNodes.Ordered (reflW D.θ 0 w) := by
  refine ⟨?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hp)
    exact ((h.1 q hq).isCompact.image (BoundsSplit.flip 0).continuous).of_isClosed_subset
      (isClosed_tsupport _) (fun x hx => ⟨_,reflT_supp hx,flip_flip _ _⟩)
  rw [reflW,List.pairwise_reverse,List.pairwise_map]
  refine h.2.imp fun {p q} e x hx y hy => ?_
  have b := e _ (reflT_supp hy) _ (reflT_supp hx)
  simp only [flip_apply,if_true,neg_lt_neg_iff] at b
  exact b

def front (D : Notes tr) (w : Word) (s : ℝ) :=
  doubled D 0 (pushed s w) (pushed s w)

def back (D : Notes tr) (w : Word) (s : ℝ) :=
  pushed (-s) w ++ pushed s (reflW D.θ 0 w)

theorem front_ordered (D : Notes tr) (a : FieldNodes.Positive w) {s : ℝ} (hs : 0 ≤ s) :
    FieldNodes.Ordered (front D w s) :=
  time_doubled D (pushed_positive hs a) (pushed_positive hs a)

theorem back_ordered (D : Notes tr) {M s : ℝ} (h : FieldNodes.Ordered w)
    (a : radius w M) (hs : M < s) : FieldNodes.Ordered (back D w s) := by
  have e := pushed_ordered (-s) h
  have b := pushed_ordered s (reflect_ordered D h)
  refine ⟨fun p hp => (List.mem_append.mp hp).elim (e.1 p) (b.1 p),
    List.pairwise_append.mpr ⟨e.2,b.2,?_⟩⟩
  intro p hp q hq x hx y hy
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hz)
  have x0 := (abs_le.mp (a r hr _ (shiftT_supp hx) 0)).2
  have y0 := (abs_le.mp (a t ht _ (reflT_supp (shiftT_supp hy)) 0)).2
  simp only [flip_apply,if_true,PiLp.sub_apply,along_time] at x0 y0
  linarith

#print axioms TimeForms.reflect_ordered
#print axioms TimeForms.front
#print axioms TimeForms.back
#print axioms TimeForms.front_ordered
#print axioms TimeForms.back_ordered

end TimeForms
end
