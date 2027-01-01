import TimeForms.DetectNull

/-! Only parity stability of the inverse image of the null space is needed from the rotation conditions. -/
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

def StarParity (P : FieldNodes.Points) (o : FieldNodes.Ops) : Prop :=
  ∀ V, o.star V ∈ FieldNodes.null P → o.star (o.par V) ∈ FieldNodes.null P

theorem rotation_parity (h : FieldNodes.RotationClauses P o) : StarParity P o := by
  have e : (-1 : SL2).1 = (-1 : SL2).1.map (starRingEnd ℂ) := by
    ext i j
    simp [Matrix.one_apply]
  intro V hV
  have a := h.star_rot (-1) (-1) (-1) (-1) e e V
  have b := h.null_rot (-1,-1) (o.star V) hV
  have x := (FieldNodes.null P).add_mem a b
  rw [sub_add_cancel] at x
  exact x

theorem null_star (a : FieldNodes.PointClauses S P o) (p : StarParity P o)
    (r : Reality S o) (e : Agrees o D) (m : ∀ μ V, D.θ μ V = lrefl (μ-1) V)
    (V : Label) (h : V ∈ FieldNodes.null P) : o.star V ∈ FieldNodes.null P := by
  let Z : Submodule ℂ Label := (FieldNodes.null P).comap o.star
  have g : Z ≤ FieldNodes.null P :=
    ordered_nullspace a Z p fun _ _ t hp q => null_pull a e r t hp q
  apply g
  change o.star (o.star V) ∈ FieldNodes.null P
  rw [star_twice e m]
  exact h

#print axioms TimeForms.StarParity
#print axioms TimeForms.rotation_parity
#print axioms TimeForms.null_star

end TimeForms
end
