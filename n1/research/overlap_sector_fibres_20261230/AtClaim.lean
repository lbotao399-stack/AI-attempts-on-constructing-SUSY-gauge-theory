import LiSets
import SzClaim

/-!
# Atomic sectors in the original Hilbert space
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorSpectrum CyclicSpectrum SectorLInfinity
namespace AtomicSector
variable {T : Theory}

structure Atom (T : Theory) (P : T.H →L[ℂ] T.H) : Prop where
  test : Single T P
  idem : P * P = P
  herm : P.adjoint = P
  nonzero : P ≠ 0
  scalar : ∀ B, Single T B → ∃ c : ℂ, P * B = c • P ∧ B * P = c • P

structure UnitVector (T : Theory) (P : T.H →L[ℂ] T.H) (u : T.U.smooth) : Prop where
  norm : ‖(u : T.H)‖ = 1
  fixed : Fixed T u
  supported : P (u : T.H) = u
  value : P T.Ω = (‖P T.Ω‖ : ℂ) • (u : T.H)

def RankOne (T : Theory) (P : T.H →L[ℂ] T.H) (u : T.U.smooth) : Prop :=
  ∀ v : T.H, P v = v → ∀ E, Projection T E →
    (E v : T.H) = ⟪(u : T.H),v⟫_ℂ • (u : T.H)

def Line (T : Theory) (P : T.H →L[ℂ] T.H) (u : T.U.smooth) : Prop :=
  ∀ v : T.H, P v = v → (Fixed T v ↔ ∃ c : ℂ, v = c • (u : T.H))

def EventClaim : Prop :=
  ∀ {T : Theory}, Seed T → ∀ {X : Type} [TopologicalSpace X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)}
    (g : S ≃⋆ₐ[ℂ] C(X,ℂ)) (μ : Measure X), AlgebraOf T S → Readout T g μ →
    ∀ Q, Events T g μ Q → ∀ x : X, 0 < μ {x} →
      Atom T (Q {x}).val ∧ ‖(Q {x}).val T.Ω‖ ^ 2 = μ.real {x} ∧
      ∀ B : S, (Q {x}).val * B.val = g B x • (Q {x}).val ∧
        B.val * (Q {x}).val = g B x • (Q {x}).val

def UnitClaim : Prop :=
  ∀ {T : Theory}, Seed T → ∀ P, Atom T P → ∃! u, UnitVector T P u

def LineClaim : Prop :=
  ∀ {T : Theory}, Seed T → Graded T → ∀ P, Atom T P → ∀ u, UnitVector T P u →
    RankOne T P u ∧ Line T P u

#print axioms AtomicSector.Atom
#print axioms AtomicSector.UnitVector
#print axioms AtomicSector.RankOne
#print axioms AtomicSector.Line
#print axioms AtomicSector.EventClaim
#print axioms AtomicSector.UnitClaim
#print axioms AtomicSector.LineClaim
end AtomicSector
