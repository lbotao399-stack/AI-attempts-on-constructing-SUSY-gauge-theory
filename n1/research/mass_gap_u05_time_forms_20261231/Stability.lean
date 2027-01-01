import TimeForms.PeriodControl

/-! A selected ordinary functional is stable under test translations tending to zero, at each sufficiently large fixed period. -/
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

theorem time_control (r : LimitIs R S) (A : Fin k → Label) (h : TimeOrdered f) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop,
      CommonControl (supportSpace f δ) (fun N => corrT R i N A) := by
  obtain ⟨B,b⟩ := r
  obtain ⟨d,hd,u⟩ := ordered_space h
  refine ⟨d,hd,period_control (fun _ => supp_closed _)
    (fun i N => corrT_continuous R i N A) ?_⟩
  intro g hg
  filter_upwards [(b k A g (u g hg)).1] with i e
  exact ⟨‖B i k A g‖ + 1, e.norm.eventually (ge_mem_nhds (lt_add_one _))⟩

theorem small_motion (r : LimitIs R S) (A : Fin k → Label) (h : TimeOrdered f)
    {v : ℕ → E4} (t : Tendsto v atTop (𝓝 0)) :
    ∀ᶠ i in atTop, Tendsto (fun N => R.corr i N A (fun j => shiftT (v N) (f j)) -
      R.corr i N A f) atTop (𝓝 0) := by
  obtain ⟨d,hd,u⟩ := time_control r A h
  have hS (j : Fin k) (g : Test) : g ∈ supportSpace f d j ↔ tsupport g ⊆ region (f j) (d/4) :=
    supp_iff (region_compact (h.1 j) _).isClosed _
  filter_upwards [u] with i e
  exact perturb e (fun N j => shiftT (v N) (f j)) f
    (fun j => (hS j _).mpr (base_mem _ (by positivity)))
    ((t.eventually (Metric.closedBall_mem_nhds _ (show 0 < d / 4 by positivity))).mono
      fun N hN j => (hS j _).mpr (move_mem (by simpa [Metric.mem_closedBall] using hN) _))
    (fun j => (translate_limit (h.1 j)).comp t)

#print axioms TimeForms.time_control
#print axioms TimeForms.small_motion

end TimeForms
end
