import TimeForms.Modulo

/-! Existence and both field clauses for one programme, plus the massless transfer to every selected limit. -/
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

def TranslationTest : Prop :=
  (∀ {tr : Trajectory} (R : Renormalization tr) S, LimitIs R S → Invariant S) ∧
  ∀ (Q : LatticeGap.Programme) (E : FieldNodes.Euclid Q),
    FieldNodes.PointFunctions Q E → FieldNodes.Translations Q E

theorem translation_test : TranslationTest :=
  ⟨fun _ _ => invariant,translations⟩

def Construction : Prop :=
  ∀ (Q : LatticeGap.Programme) (E : FieldNodes.Euclid Q) (D : Notes Q.tr),
    Grid D → FaceInputs D → Near Q.tr (Xi.corrA Q.R) (corrAO (restore D)) →
    FieldNodes.PointFunctions Q E → FieldNodes.AdjointIsReflection E D → FieldNodes.Rotations Q E →
    FieldNodes.Translations Q E ∧ FieldNodes.ReflectionPositivity Q E ∧
    (FilledMass (actualNotes D) → Nonempty (LatticeGap.Selection Q.R))

theorem construction : Construction := by
  intro Q E D g h q a b p
  exact ⟨translations Q E a,modulo_leaf g h q a b p,fun f => (h.native g f).selection q⟩

def Transfer : Prop :=
  ∀ {tr : Trajectory} (D D₀ : Notes tr), Grid D → FaceInputs D → AgreesAtZero (restore D) D₀ →
    ∀ R₀ : Renormalization (massless tr), Near (massless tr) (Xi.corrA R₀) (corrAO D₀.R) →
    ∀ (s : LatticeGap.Selection R₀) (P : FieldNodes.Points) (o : FieldNodes.Ops),
      FieldNodes.PointClauses s.S P o → FieldNodes.RotationClauses P o → Compatible D P o →
      FieldNodes.TranslationClause P ∧ FieldNodes.ReflectionClauses s.S P o

theorem transfer : Transfer := by
  intro tr D D₀ g h u R₀ q s P o a p b
  have r := reads_of_selection (contact_match (compare_all u.1 u.2) q) s
  exact ⟨point_translation (selection_invariant s) a,r.modulo g h a p b⟩

#print axioms TimeForms.TranslationTest
#print axioms TimeForms.translation_test
#print axioms TimeForms.Construction
#print axioms TimeForms.construction
#print axioms TimeForms.Transfer
#print axioms TimeForms.transfer

end TimeForms
end
