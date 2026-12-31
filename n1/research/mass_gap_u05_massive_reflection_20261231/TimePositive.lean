import MassBridge.Adjoint

/-! Positivity for every selection of the ordinary representative, without assuming a filled torus, a common period grid or any massless comparison. -/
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
variable {u v : Word} {p c : ℕ → ℕ} {B : ℕ → Schwinger} {S : Schwinger}
variable {G : Set Label} {A : Fin k → Fin k → ℂ}
variable {o : FieldNodes.Ops}

def TimeGram (D : Notes tr) (R : Renormalization tr) : Prop :=
  ∀ (s : LatticeGap.Selection R) (k : ℕ) (W : Fin k → Word), (∀ j, FieldNodes.Positive (W j)) →
    Gram (schwingerMatrix D s.S 0 W)

theorem FaceInputs.time (h : FaceInputs D) (b : Beside R D) : TimeGram D R := by
  intro s k W hw
  obtain ⟨B,u⟩ := selected_time s
  exact cone_limit s.hp s.hc (beside_paired b s.hp s.hc u hw)
    (eventually_cone h.periods fun j => time_upper (hw j))

theorem TimeGram.exact (h : TimeGram D R) (r : Agrees o D)
    (s : LatticeGap.Selection R) (c : Fin k → ℂ) (F F' : Fin k → FieldNodes.Wd)
    (e : ∀ j, FieldNodes.Positive (F j)) (t : ∀ j, FieldNodes.Reflected o (F j) (F' j)) :
    ∃ z : ℝ, 0 ≤ z ∧ FieldNodes.form s.S c c F' F = (z:ℂ) := by
  have b : F' = fun j => reflW D.θ 0 (F j) := funext fun j => time_reflected r (t j)
  rw [b]
  exact h s k F e c

theorem FaceInputs.positive (h : FaceInputs D) (b : Beside R D) (r : Agrees o D)
    (s : LatticeGap.Selection R) (n : ℕ) (c : Fin n → ℂ) (F F' : Fin n → FieldNodes.Wd)
    (e : ∀ j, FieldNodes.Positive (F j)) (t : ∀ j, FieldNodes.Reflected o (F j) (F' j)) :
    0 ≤ (FieldNodes.form s.S c c F' F).re := by
  obtain ⟨z,p,a⟩ := (h.time b).exact r s c F F' e t
  rwa [a,Complex.ofReal_re]

theorem FaceInputs.involution (h : FaceInputs D) (r : Agrees o D) (P : FieldNodes.Points)
    (V : Label) : o.star (o.star V) - V ∈ FieldNodes.null P := by
  rw [star_twice r h.label,sub_self]
  exact zero_mem _

#print axioms MassBridge.TimeGram
#print axioms MassBridge.FaceInputs.time
#print axioms MassBridge.TimeGram.exact
#print axioms MassBridge.FaceInputs.positive
#print axioms MassBridge.FaceInputs.involution

end MassBridge
end
