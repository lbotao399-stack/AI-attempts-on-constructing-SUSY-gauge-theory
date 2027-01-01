import TimeForms.Along

/-! Geometry of shifted, reflected and ordered products on the time axis. -/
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

theorem pushed_reflect (D : Notes tr) (t : ℝ) (w : Word) :
    reflW D.θ 0 (pushed t w) = pushed (-t) (reflW D.θ 0 w) := by
  simp only [pushed,stepWord,reflW,List.map_reverse,List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => Prod.ext rfl ?_
  ext x
  change star (p.2 (BoundsSplit.flip 0 x - along t)) =
    star (p.2 (BoundsSplit.flip 0 (x - along (-t))))
  rw [map_sub (BoundsSplit.flip 0),along_flip,neg_neg]

theorem pushed_eq {t : ℝ} (h : FieldNodes.Moved (t • FieldNodes.e0) u v) : v = pushed t u := by
  induction h with
  | nil => rfl
  | @cons p q a b e _ ih =>
    change q :: b = shiftM (along t) p :: pushed t a
    rw [ih]
    refine congrArg (fun m => m :: pushed t a) (Prod.ext e.1 ?_)
    ext x
    simpa only [sub_add_cancel,along] using e.2 (x - along t)

theorem shift_compact {f : Test} (h : HasCompactSupport f) (y : E4) :
    HasCompactSupport (shiftT y f) := by
  exact (h.isCompact.image (continuous_id.add (continuous_const (y := y)))).of_isClosed_subset
    (isClosed_tsupport _) fun x hx => ⟨x-y,shiftT_supp hx,sub_add_cancel x y⟩

theorem pushed_ordered (t : ℝ) (h : FieldNodes.Ordered w) :
    FieldNodes.Ordered (pushed t w) := by
  refine ⟨?_,List.pairwise_map.mpr ?_⟩
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    exact shift_compact (h.1 p hp) _
  refine h.2.imp fun {p q} e x hx y hy => ?_
  have a := e _ (shiftT_supp hx) _ (shiftT_supp hy)
  exact (sub_lt_sub_iff_right _).mp a

theorem pushed_positive {t : ℝ} (ht : 0 ≤ t) (h : FieldNodes.Positive w) :
    FieldNodes.Positive (pushed t w) := by
  refine ⟨pushed_ordered t h.1,?_⟩
  intro q hq x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  have e := h.2 p hp _ (shiftT_supp hx)
  rw [PiLp.sub_apply,along_time] at e
  linarith

#print axioms TimeForms.pushed_reflect
#print axioms TimeForms.pushed_eq
#print axioms TimeForms.shift_compact
#print axioms TimeForms.pushed_ordered
#print axioms TimeForms.pushed_positive

end TimeForms
end
