import GsClaim

/-!
# Pointwise states and the cyclic Hilbert spaces of the local word algebra
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open SectorSpectrum
namespace SectorGNS
variable {T : Theory} {X : Type} [TopologicalSpace X]

/-- Formal adjoint on the original common domain. -/
def Adj (T : Theory) (A D : localPoly T) : Prop :=
  ∀ v w : T.U.smooth, ⟪(w : T.H),(A.val v : T.H)⟫_ℂ = ⟪(D.val w : T.H),(v : T.H)⟫_ℂ

/-- Positive and normalized on the polynomial algebra. -/
def State (T : Theory) (φ : localPoly T →ₗ[ℂ] ℂ) : Prop :=
  (∀ J : localPoly T, J.val = 1 → φ J = 1) ∧
  (∀ A D : localPoly T, Adj T A D → φ D = conj (φ A)) ∧
  ∀ A D Y : localPoly T, Adj T A D → Y.val = D.val * A.val →
    (φ Y).im = 0 ∧ 0 ≤ (φ Y).re

def atPoint (F : localPoly T →ₗ[ℂ] C(X,ℂ)) (x : X) : localPoly T →ₗ[ℂ] ℂ :=
  (ContinuousMap.evalCLM ℂ x).toLinearMap.comp F

/-- Operators are defined on the range of the polynomial vectors. -/
structure Fiber (T : Theory) where
  H : Type
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  read : localPoly T →ₗ[ℂ] H
  dense : DenseRange read
  act : localPoly T →ₗ[ℂ] Module.End ℂ (LinearMap.range read)

def pair (Q : Fiber T) (A B : localPoly T) : ℂ :=
  letI := Q.normed
  letI := Q.inner
  ⟪Q.read A,Q.read B⟫_ℂ

def size (Q : Fiber T) (A : localPoly T) : ℝ :=
  letI := Q.normed
  ‖Q.read A‖

def Cyclic (T : Theory) (φ : localPoly T →ₗ[ℂ] ℂ) (Q : Fiber T) : Prop :=
  letI := Q.normed
  letI := Q.inner
  (∀ A D B Y : localPoly T, Adj T A D → Y.val = D.val * B.val → pair Q A B = φ Y) ∧
  (∀ A D Y : localPoly T, Adj T A D → Y.val = D.val * A.val →
    (Q.read A = 0 ↔ φ Y = 0)) ∧
  (∀ A B Y : localPoly T, Y.val = A.val * B.val →
    Q.act A (Q.read.rangeRestrict B) = Q.read.rangeRestrict Y ∧
      Q.act Y = Q.act A * Q.act B ∧ (Q.read B = 0 → Q.read Y = 0)) ∧
  (∀ A D : localPoly T, Adj T A D → ∀ u v : LinearMap.range Q.read,
    ⟪(v : Q.H),(Q.act A u : Q.H)⟫_ℂ = ⟪(Q.act D v : Q.H),(u : Q.H)⟫_ℂ) ∧
  ∀ J : localPoly T, J.val = 1 → size Q J = 1 ∧ Q.act J = 1 ∧
    ∀ A : localPoly T, Q.act A (Q.read.rangeRestrict J) = Q.read.rangeRestrict A ∧
      pair Q J A = φ A

def Coordinates (T : Theory) (E : T.H → T.U.smooth)
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ))
    (F : localPoly T →ₗ[ℂ] C(X,ℂ)) : Prop :=
  ∀ A : localPoly T, ∀ Z : S, SectorLimit.LiftFor T E A.val Z.val → F A = g Z

def StateClaim : Prop :=
  ∀ {T : Theory} {X : Type} [TopologicalSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ)),
    Seed T → Graded T → AlgebraOf T S → ∀ E, Projection T E →
    ∃! F : localPoly T →ₗ[ℂ] C(X,ℂ), Coordinates T E g F ∧ ∀ x, State T (atPoint F x)

def CyclicClaim : Prop :=
  ∀ {T : Theory}, Seed T → ∀ φ, State T φ → ∃ Q, Cyclic T φ Q

#print axioms SectorGNS.Adj
#print axioms SectorGNS.State
#print axioms SectorGNS.atPoint
#print axioms SectorGNS.Fiber
#print axioms SectorGNS.pair
#print axioms SectorGNS.size
#print axioms SectorGNS.Cyclic
#print axioms SectorGNS.Coordinates
#print axioms SectorGNS.StateClaim
#print axioms SectorGNS.CyclicClaim
end SectorGNS
