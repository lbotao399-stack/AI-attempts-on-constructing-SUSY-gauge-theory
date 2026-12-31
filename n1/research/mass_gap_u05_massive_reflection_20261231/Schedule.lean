import MassBridge.SmallBeta

/-! An explicit residual trajectory over any supplied spacings, boxes and couplings. Its means have polynomial growth even though its vacuum ratio does not. -/
noncomputable section
namespace MassBridge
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

def rootSchedule (tr : Trajectory) : Trajectory :=
  { tr with
    m := fun _ N => tr.a N * Real.sqrt (tr.a N)
    m_nonneg := fun _ N => mul_nonneg (tr.a_pos N).le (Real.sqrt_nonneg _)
    m_lim := fun i K => by
      apply (sqrt_small tr i K).congr'
      refine Eventually.of_forall fun N => ?_
      dsimp only
      rw [mul_comm (tr.a N),mul_div_cancel_right₀ _ (tr.a_pos N).ne'] }

theorem scheduled (tr : Trajectory) (i : ℕ) : Residual (rootSchedule tr) i :=
  Eventually.of_forall fun N =>
    ⟨Real.sqrt (tr.a N),Real.sqrt_nonneg _,rfl,(Real.sq_sqrt (tr.a_pos N).le).symm.le⟩

theorem scheduled_means (tr : Trajectory) (i : ℕ) (R : Renormalization (rootSchedule tr)) :
    ScalarPowers (rootSchedule tr) (exactNumbers R) i ∧
      ¬ SeaDisk.Priced (rootSchedule tr) i ((rootSchedule tr).m i) :=
  ⟨actual_powers (scheduled tr i).floor R,(scheduled tr i).unpriced⟩

theorem actual_period (h : Floor tr i) (p : Covariant D.R)
    (l : ∀ μ V, D.θ μ V = lrefl (μ-1) V) (c : Conventions D)
    (a : FaceCondition (actualNotes D) i) : MassivePeriod (actualNotes D) i :=
  massive_period h (actual_numbers p l) (actual_powers h (restore D)) (actual_conventions c) a

#print axioms MassBridge.rootSchedule
#print axioms MassBridge.scheduled
#print axioms MassBridge.scheduled_means
#print axioms MassBridge.actual_period

end MassBridge
end
