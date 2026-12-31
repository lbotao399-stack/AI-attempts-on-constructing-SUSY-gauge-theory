import TimeForms.NullRelation

/-! Use the canonical lattice adjoint during the proof, then descend to the chosen representatives. -/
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
variable {o' : FieldNodes.Ops} {C : ℝ}

def latticeOps (o : FieldNodes.Ops) : FieldNodes.Ops :=
  { o with
    star := lrefl ((0:Fin 4) - 1)
    star_dim := fun _ _ v => lrefl_dim _ v }

theorem lattice_point (a : FieldNodes.PointClauses S P o) :
    FieldNodes.PointClauses S P (latticeOps o) :=
  ⟨a.empty,a.smooth,a.kernel,a.even,a.odd⟩

theorem lattice_agrees (o : FieldNodes.Ops) (m : ∀ μ V, D.θ μ V = lrefl (μ-1) V) :
    Agrees (latticeOps o) D := fun V => (m 0 V).symm

def Compatible (D : Notes tr) (P : FieldNodes.Points) (o : FieldNodes.Ops) :=
  ∀ V, D.θ 0 V - o.star V ∈ FieldNodes.null P

theorem lattice_matches (m : ∀ μ V, D.θ μ V = lrefl (μ-1) V) (e : Compatible D P o) :
    agreesMod (latticeOps o) o P := by
  intro V
  rw [lattice_agrees o m V]
  exact e V

theorem agreesMod.mem (e : agreesMod o' o P) (V : Label) :
    o'.star V ∈ FieldNodes.null P ↔ o.star V ∈ FieldNodes.null P := by
  constructor
  · intro h
    simpa using (FieldNodes.null P).sub_mem h (e V)
  intro h
  simpa using (FieldNodes.null P).add_mem (e V) h

theorem lattice_parity (e : agreesMod (latticeOps o) o P) (p : StarParity P o) :
    StarParity P (latticeOps o) :=
  fun V v => (e.mem _).mpr (p _ ((e.mem V).mp v))

#print axioms TimeForms.latticeOps
#print axioms TimeForms.lattice_point
#print axioms TimeForms.lattice_agrees
#print axioms TimeForms.Compatible
#print axioms TimeForms.lattice_matches
#print axioms TimeForms.agreesMod.mem
#print axioms TimeForms.lattice_parity

end TimeForms
end
