import TimeForms.Rounding

/-! The original and rounded translated test supports fit into every sufficiently large period. -/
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
variable {K : Set ℝ} {f : Fin k → Test} {A : Fin k → Label} {d : Fin k → ℝ}
variable {x : Fin k → E4} {ε : ℝ}
open LatticeDag.ChargeWitness
variable {Q : LatticeGap.Programme} {E : FieldNodes.Euclid Q} {y₀ : E4}

theorem in_box_tests (tr : Trajectory) (h : TimeOrdered f) :
    ∀ᶠ i in atTop, ∀ j, InBox tr i (f j) := by
  refine eventually_all.mpr fun j => ?_
  obtain ⟨M,b⟩ := (h.1 j).isCompact.isBounded.subset_closedBall 0
  filter_upwards [tr.side_lim.eventually_gt_atTop (2*M)] with i e x hx μ
  linarith [coord_abs (b hx) μ]

theorem in_box_small (tr : Trajectory) (h : TimeOrdered f)
    {v : ℕ → E4} (t : Tendsto v atTop (𝓝 0)) :
    ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ j, InBox tr i (shiftT (v N) (f j)) := by
  have g : ∀ᶠ i in atTop, ∀ j, ∀ᶠ N in atTop, InBox tr i (shiftT (v N) (f j)) := by
    refine eventually_all.mpr fun j => ?_
    obtain ⟨M,b⟩ := (region_compact (h.1 j) 1).isBounded.subset_closedBall 0
    filter_upwards [tr.side_lim.eventually_gt_atTop (2*M)] with i e
    filter_upwards [t.eventually (Metric.closedBall_mem_nhds 0 one_pos)] with N u x hx μ
    have a := move_mem (v := v N) (mem_closedBall_zero_iff.mp u) (f j)
    linarith [coord_abs (b (a hx)) μ]
  exact g.mono fun _ e => eventually_all.mpr e

theorem exact_round (R : Renormalization tr) (A : Fin k → Label)
    (h : TimeOrdered f) (y : E4) :
    ∀ᶠ i in atTop, ∀ᶠ N in atTop, R.corr i N A
      (fun j => shiftT (rounding tr y N) (shiftT y (f j))) = R.corr i N A f := by
  filter_upwards [in_box_tests tr h,in_box_small tr (shift_ordered h y) (rounding_zero tr y)]
    with i a b
  filter_upwards [b] with N u
  exact LatticeMove.corr_translate R i N A (steps tr y N)
    (fun j x => by rw [round_test];rfl) a u

#print axioms TimeForms.in_box_tests
#print axioms TimeForms.in_box_small
#print axioms TimeForms.exact_round

end TimeForms
end
