import TimeForms.FitsShift

/-! Translation invariance of every selected smeared functional. No signed interface, grid or mass comparison enters. -/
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

def Invariant (S : Schwinger) : Prop :=
  ∀ (k : ℕ) (A : Fin k → Label) (f : Fin k → Test), TimeOrdered f →
    ∀ y : E4, S k A (fun j => shiftT y (f j)) = S k A f

theorem invariant (r : LimitIs R S) : Invariant S := by
  intro k A f h y
  have m := small_motion r A (shift_ordered h y) (rounding_zero tr y)
  obtain ⟨B,b⟩ := r
  obtain ⟨a,c⟩ := b k A f h
  obtain ⟨a',c'⟩ := b k A _ (shift_ordered h y)
  refine tendsto_nhds_unique_of_eventuallyEq c' c ?_
  filter_upwards [a,a',m,exact_round R A h y] with i u v e t
  have p := e.add v
  rw [zero_add] at p
  refine tendsto_nhds_unique_of_eventuallyEq p u ?_
  filter_upwards [t] with N z
  exact (sub_add_cancel _ _).trans z

theorem selection_invariant (s : LatticeGap.Selection R) : Invariant s.S :=
  invariant s.limit

#print axioms TimeForms.Invariant
#print axioms TimeForms.invariant
#print axioms TimeForms.selection_invariant

end TimeForms
end
