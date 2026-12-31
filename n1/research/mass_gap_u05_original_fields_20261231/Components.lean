import OriginalFields.Assembly

/-! Statements for finite alphabets, the original ordinary fields, ordered estimates and the sector application. -/
noncomputable section
namespace OriginalFields
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact
open LatticeDag.Exchange PairedWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}
open LatticeDag.Symmetry LatticeDag.OneMap
variable {R : Renormalization tr} {y : ℕ → ℕ → Label → Test → ℂ}
variable {u v : Word} {p c : ℕ → ℕ} {B : ℕ → Schwinger} {S : Schwinger}
variable {G : Set Label}
open MassBridge
variable {o : FieldNodes.Ops} {P : FieldNodes.Points}
open TimeForms
variable {σ : Trajectory} {T : Renormalization σ} {s t M : ℝ}
variable {𝓐 : Finset Label} {z₀ : MassLift.Scalar}
variable {Q : LatticeGap.Programme} {E : FieldNodes.Euclid Q}

def Centering : Prop :=
  ∀ {tr : Trajectory} (D : Notes tr), (∀ μ V, D.θ μ V = lrefl (μ-1) V) →
    Conventions D → ReflectionPositive D → FiniteBounds D → FiniteTail D

theorem centering : Centering := fun _ => positive_tail

def Ordinary : Prop :=
  ∀ {tr : Trajectory} (R : Renormalization tr) (z : MassLift.Scalar) (D : Notes tr),
    BoundsSplit.Leaves R z D → FiniteBounds D → (∀ μ V, D.θ μ V = lrefl (μ-1) V) →
    ∀ (s : LatticeGap.Selection R) (P : FieldNodes.Points) (o : FieldNodes.Ops),
      FieldNodes.PointClauses s.S P o → FieldNodes.RotationClauses P o → Compatible D P o →
      FieldNodes.ReflectionClauses s.S P o

theorem ordinary : Ordinary := fun _ _ _ b a m s _ _ => ordinary_reflection b a m s

def FromFour : Prop :=
  ∀ (Q : LatticeGap.Programme) (E : FieldNodes.Euclid Q) (D : Notes Q.tr) (f : Ordered.Fields Q),
    Grid D → Conventions D → ScalarTranslation D → (∀ μ V, D.θ μ V = lrefl (μ-1) V) →
    Ordered.Contact D f → Four D f → FieldNodes.AdjointIsReflection E D →
    FieldNodes.PointFunctions Q E → FieldNodes.Rotations Q E →
    FieldNodes.Derivatives Q E → FieldConclusion Q E

theorem from_four : FromFour := fun _ _ _ _ => assemble

def SectorFields : Prop :=
  ∀ (Q : LatticeGap.Programme) (E : FieldNodes.Euclid Q) (D : Notes Q.tr)
    (X : LatticeGap.Xi.Auxiliary Q) (n : FieldNodes.Names) (f : Ordered.Fields Q),
    OneMap.Renorm X D → Grid D → Ordered.Contact D f → Ordered.Leaves X D E n f →
    Energy.Choice Q.tr → Energy.FluxFormula D n → FieldNodes.AdjointIsReflection E D →
    (Energy.Choice Q.tr → Energy.BoxFlux Q n → FieldNodes.PointFunctions Q E) →
    (Energy.Choice Q.tr → Energy.BoxFlux Q n → FieldNodes.Rotations Q E) →
    FieldNodes.Derivatives Q E → FieldNodes.LatticeFacts Q E

theorem sector_fields : SectorFields := fun _ _ _ _ _ _ => original_facts

#print axioms OriginalFields.Centering
#print axioms OriginalFields.centering
#print axioms OriginalFields.Ordinary
#print axioms OriginalFields.ordinary
#print axioms OriginalFields.FromFour
#print axioms OriginalFields.from_four
#print axioms OriginalFields.SectorFields
#print axioms OriginalFields.sector_fields

end OriginalFields
end
