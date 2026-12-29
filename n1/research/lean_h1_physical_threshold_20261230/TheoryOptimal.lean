import TheoryCut
import TheoryModel

/-!
# A unique, strictly positive, finite floor for each theory

Its description via the original Hamiltonian uses no auxiliary model.
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace GoT.Physical
open GoT.Ward

variable {T : Theory}

/-- Read the edge in the chosen joint spectrum. -/
def edge (M : Model T) : ℝ := -Real.log ‖M.J.buffer - M.J.cut 0‖

theorem probe (h : SYM T) (M : Model T) : M.Z.probeOutput := by
  obtain ⟨gi, gl, gs⟩ := WardProof.GroupFacts
  exact M.Z.probe_output (excited h M.toBase) (step_lt_one h M)

theorem edge_pos (h : SYM T) (M : Model T) : 0 < edge M :=
  neg_pos.mpr (Real.log_neg (excited h M.toBase) (step_lt_one h M))

theorem best_floor (h : SYM T) (M : Model T) :
    IsGreatest {d : ℝ | EnergyFloor T d} (edge M) := by
  have a := probe h M
  refine ⟨(floor_iff_word h M (edge_pos h M)).mpr a.2.2.1, ?_⟩
  intro d hd
  by_cases p : 0 < d
  · have b := Real.log_le_log (excited h M.toBase) (step_of_floor h M hd)
    rw [Real.log_exp] at b
    exact le_neg.mpr b
  exact (not_lt.mp p).trans (edge_pos h M).le

theorem edge_independent (h : SYM T) (M N : Model T) : edge M = edge N :=
  (best_floor h M).unique (best_floor h N)

theorem floor_le (h : SYM T) (M : Model T) (d : ℝ) : EnergyFloor T d ↔ d ≤ edge M := by
  refine ⟨fun l => (best_floor h M).2 l, fun le v hv => ?_⟩
  exact (mul_le_mul_of_nonneg_right le (sq_nonneg _)).trans ((best_floor h M).1 v hv)

#print axioms GoT.Physical.edge
#print axioms GoT.Physical.probe
#print axioms GoT.Physical.edge_pos
#print axioms GoT.Physical.best_floor
#print axioms GoT.Physical.edge_independent
#print axioms GoT.Physical.floor_le
end GoT.Physical
