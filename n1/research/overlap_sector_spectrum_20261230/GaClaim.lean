import VaClaim
import WtStmt

/-!
# Old-label words, the finite chiral action and a vacuum-preserving implementer
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorSymmetry
variable {T : Theory}

def Allowed (T : Theory) (M : Submodule ℂ T.L) (l : List (T.L × Test)) : Prop :=
  ∀ a ∈ l, a.1 ∈ M ∧ HasCompactSupport a.2

def changeLabels (T : Theory) (γ : T.L → T.L) (l : List (T.L × Test)) :
    List (T.L × Test) := l.map fun p => (γ p.1,p.2)

def result (T : Theory) (l : List (T.L × Test)) : T.H := word T l T.Ω

def Total (T : Theory) (M : Submodule ℂ T.L) : Prop :=
  Dense ((Submodule.span ℂ {v | ∃ l, Allowed T M l ∧ v = result T l}) : Set T.H)

structure Stable (T : Theory) (M : Submodule ℂ T.L) : Prop where
  star : ∀ V ∈ M, T.star V ∈ M
  par : ∀ V ∈ M, T.par V ∈ M

structure Fourth (T : Theory) (M : Submodule ℂ T.L) (γ : T.L → T.L) : Prop where
  label : ∀ V ∈ M, γ V ∈ M
  cycle : ∀ V ∈ M, γ (γ (γ (γ V))) = V

def Gram (T : Theory) (M : Submodule ℂ T.L) (γ : T.L → T.L) : Prop :=
  ∀ l, Allowed T M l → ∀ m, Allowed T M m →
    ⟪result T (changeLabels T γ l),result T (changeLabels T γ m)⟫_ℂ =
      ⟪result T l,result T m⟫_ℂ

def Implements (T : Theory) (M : Submodule ℂ T.L) (γ : T.L → T.L)
    (G : T.H ≃ₗᵢ[ℂ] T.H) : Prop :=
  ∀ l, Allowed T M l → G (result T l) = result T (changeLabels T γ l)

def UnitaryClaim : Prop :=
  ∀ {T : Theory} {M : Submodule ℂ T.L} {γ : T.L → T.L},
    Total T M → Fourth T M γ → (Gram T M γ ↔ ∃! G, Implements T M γ G)

def VacuumClaim : Prop :=
  ∀ {T : Theory} {M : Submodule ℂ T.L} {γ : T.L → T.L},
    Seed T → Total T M → Fourth T M γ → ∀ G, Implements T M γ G →
    G (T.Ω : T.H) = T.Ω ∧ (∀ v, G (G (G (G v))) = v) ∧
    (∀ x v, G (T.U.trans x v) = T.U.trans x (G v)) ∧
    (∀ E, Projection T E → ∀ v, G (E v) = (E (G v) : T.H)) ∧
    ∀ v : T.U.smooth, ∃ w : T.U.smooth, (w : T.H) = G (v : T.H) ∧
      ∀ V ∈ M, ∀ h : Test, HasCompactSupport h →
        G (T.field V h v) = (T.field (γ V) h w : T.H)

#print axioms SectorSymmetry.Allowed
#print axioms SectorSymmetry.changeLabels
#print axioms SectorSymmetry.result
#print axioms SectorSymmetry.Total
#print axioms SectorSymmetry.Stable
#print axioms SectorSymmetry.Fourth
#print axioms SectorSymmetry.Gram
#print axioms SectorSymmetry.Implements
#print axioms SectorSymmetry.UnitaryClaim
#print axioms SectorSymmetry.VacuumClaim
end SectorSymmetry
