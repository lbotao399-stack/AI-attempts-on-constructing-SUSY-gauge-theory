import TimeForms.Translated

/-! The exact translation and reflection leaves for an arbitrary lattice programme. -/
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

theorem point_translation (h : Invariant S) (a : FieldNodes.PointClauses S P o) :
    FieldNodes.TranslationClause P :=
  fun _ y _ A e => unique_point (translate_repr h a y) a e A

theorem translations (Q : LatticeGap.Programme) (E : FieldNodes.Euclid Q)
    (a : FieldNodes.PointFunctions Q E) : FieldNodes.Translations Q E :=
  fun s => point_translation (selection_invariant s) (a s)

theorem reflectionPositivity {D : Notes Q.tr} (g : Grid D) (h : FaceInputs D)
    (q : Near Q.tr (Xi.corrA Q.R) (corrAO (restore D))) (a : FieldNodes.PointFunctions Q E)
    (b : ∀ s, Agrees (E.o s) D) (p : FieldNodes.Rotations Q E) :
    FieldNodes.ReflectionPositivity Q E :=
  fun s => reflection_of_selection g h q s (a s) (b s) (p s)

#print axioms TimeForms.point_translation
#print axioms TimeForms.translations
#print axioms TimeForms.reflectionPositivity

end TimeForms
end
