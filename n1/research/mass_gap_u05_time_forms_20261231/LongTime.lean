import TimeForms.Pair

/-! The full large-time part of the field reflection clauses, including arbitrary moved words. -/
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

def BoundedTime (S : Schwinger) (o : FieldNodes.Ops) : Prop :=
  ∀ F F' (Ft : ℝ → FieldNodes.Wd), FieldNodes.Positive F →
    FieldNodes.Reflected o F F' →
    (∀ t ≥ 0, FieldNodes.Moved (t • FieldNodes.e0) F (Ft t)) →
    ∃ C : ℝ, ∀ t ≥ 0, ‖FieldNodes.val S (F' ++ Ft t)‖ ≤ C

theorem Reads.bounded (r : Reads D S) (g : Grid D) (h : FaceInputs D)
    (a : FieldNodes.PointClauses S P o) (b : Agrees o D) :
    BoundedTime S o := by
  intro F F' Ft hF e u
  obtain ⟨C,y⟩ := r.diagonal g h a hF
  refine ⟨C,fun t ht => ?_⟩
  have p : ∀ j, FieldNodes.Positive (![F,pushed t F] j) := by
    intro j
    fin_cases j
    · exact hF
    exact pushed_positive ht hF
  have z := y 0 le_rfl
  rw [front,pushed_zero] at z
  rw [time_reflected b e,pushed_eq (u t ht)]
  have m := r.gram h p
  let A := schwingerMatrix D S 0 (![F,pushed t F])
  change Gram A at m
  have y' := y t ht
  change (A 0 0).re ≤ C at z
  change (A 1 1).re ≤ C at y'
  change ‖A 0 1‖ ≤ C
  exact pair_norm m z y'

#print axioms TimeForms.BoundedTime
#print axioms TimeForms.Reads.bounded

end TimeForms
end
