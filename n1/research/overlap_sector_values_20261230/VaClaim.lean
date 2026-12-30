import VcStatements

/-!
# Operator-valued fields on the space of translation-invariant vectors
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorValue
variable {T : Theory}

def Translations (T : Theory) : Prop :=
  ∀ V y (h h' : Test), (∀ x, h' (x + y) = h x) → ∀ v : T.U.smooth,
    T.U.trans y (T.field V h v) =
      (T.field V h' ⟨T.U.trans y v,PoincareRep.trans_mem v.2 y⟩ : T.H)

def Envelope (T : Theory) (V : T.L) (C : ℝ) (s : Finset (ℕ × ℕ)) : Prop :=
  ∀ (h : Test) (v : T.U.smooth), Fixed T v →
    ‖(T.field V h v : T.H)‖ ≤ C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h * ‖(v : T.H)‖

def OnFixed (T : Theory) : Prop :=
  ∀ V, ∃ C s, 0 ≤ C ∧ Envelope T V C s

def EnergyBound (T : Theory) : Prop :=
  ∀ V, ∃ N : ℕ, ∀ k, ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), ∀ (h : Test) v,
    ‖(T.U.energy k (T.field V h v) : T.H)‖ ≤
      C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h * ‖(T.U.energy (k + N) v : T.H)‖

def Values (T : Theory) (E : T.H → T.U.smooth)
    (z : T.L →ₗ[ℂ] (T.H →L[ℂ] T.H)) : Prop :=
  ∀ V (h : Test) (v : T.H),
    (E (T.field V h (E v)) : T.H) = (∫ x, h x) • z V v

def BoundClaim : Prop := ∀ {T : Theory}, EnergyBound T → OnFixed T

def UniqueClaim : Prop :=
  ∀ {T : Theory}, Translations T → OnFixed T → ∀ E : T.H → T.U.smooth,
    Projection T E → ∃! z, Values T E z

def NormClaim : Prop :=
  ∀ {T : Theory} {E : T.H → T.U.smooth}, Projection T E →
    ∀ z, Values T E z → ∀ V C s, 0 ≤ C → Envelope T V C s →
      ∀ h : Test, ‖(∫ x, h x)‖ * ‖z V‖ ≤ C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h

def AlgebraClaim : Prop :=
  ∀ {T : Theory}, Seed T → Graded T → ∀ E : T.H → T.U.smooth, Projection T E →
    ∀ z, Values T E z → ∀ V,
      Corner T (z V) ∧ z (T.star V) = (z V).adjoint ∧
      (T.par V = -V → z V = 0) ∧
      ∃! Z, Lifts T (z V) Z ∧ ‖Z‖ = ‖z V‖

#print axioms SectorValue.Translations
#print axioms SectorValue.Envelope
#print axioms SectorValue.OnFixed
#print axioms SectorValue.EnergyBound
#print axioms SectorValue.Values
#print axioms SectorValue.BoundClaim
#print axioms SectorValue.UniqueClaim
#print axioms SectorValue.NormClaim
#print axioms SectorValue.AlgebraClaim
end SectorValue
