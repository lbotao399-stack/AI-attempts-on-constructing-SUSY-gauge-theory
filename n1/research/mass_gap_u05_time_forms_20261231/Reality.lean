import TimeForms.Fixed

/-! Reflection reality and the positive form for every ordered reading. -/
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

def Reality (S : Schwinger) (o : FieldNodes.Ops) : Prop :=
  ∀ u v, FieldNodes.Ordered u → FieldNodes.Reflected o u v →
    FieldNodes.val S v = star (FieldNodes.val S u)

theorem Reads.real (r : Reads D S) (h : FaceInputs D) (g : Grid D) (e : Agrees o D) :
    Reality S o := by
  intro u v a f
  obtain ⟨j,b⟩ := early_push g a
  have t := (grid_fits g).mono fun _ t => fits_nat t j
  have m := t.mono fun _ t => fits_neg t
  have y := r.adjoint h b
  rw [pushed_reflect,r.move a _ t,r.move (reflect_ordered D a) _ m] at y
  rw [time_reflected e f,y]

theorem Reads.form (r : Reads D S) (h : FaceInputs D) (e : Agrees o D)
    (a : Fin k → ℂ) (F F' : Fin k → FieldNodes.Wd)
    (b : ∀ j, FieldNodes.Positive (F j)) (f : ∀ j, FieldNodes.Reflected o (F j) (F' j)) :
    ∃ z : ℝ, 0 ≤ z ∧ FieldNodes.form S a a F' F = (z:ℂ) := by
  have x : F' = fun j => reflW D.θ 0 (F j) := funext fun j => time_reflected e (f j)
  rw [x]
  exact r.gram h b a

#print axioms TimeForms.Reality
#print axioms TimeForms.Reads.real
#print axioms TimeForms.Reads.form

end TimeForms
end
