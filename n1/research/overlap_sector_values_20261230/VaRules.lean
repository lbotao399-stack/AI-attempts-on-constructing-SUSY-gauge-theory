import VaClaim

/-!
# Derivatives, compact charge tests and polynomial Lorentz covariance
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorValue
variable {T : Theory}

def Derivatives (T : Theory) : Prop :=
  ∀ V μ (h h' : Test),
    (∀ x, h' x = fderiv ℝ h x (EuclideanSpace.single μ 1)) →
    T.field (T.der μ V) h = (if μ = 0 then -Complex.I else -1) • T.field V h'

structure Variations (T : Theory) : Prop where
  star : ∀ a (v w : T.U.smooth),
    ⟪(w : T.H),(T.Qb a v : T.H)⟫_ℂ = -⟪(T.Q a w : T.H),(v : T.H)⟫_ℂ
  kills : ∀ v : T.U.smooth, Fixed T v → ∀ a, T.Q a v = 0 ∧ T.Qb a v = 0
  variation : ∀ a V (h : Test), HasCompactSupport h →
    T.Q a * T.field V h - T.field (T.par V) h * T.Q a = T.field (T.δ a V) h ∧
    T.Qb a * T.field V h - T.field (T.par V) h * T.Qb a = T.field (T.δb a V) h

structure Rotations (T : Theory) : Prop where
  lor : ∀ V (A A' : SL2) (h h' : Test), A'.1 = A.1.map conj →
    (∀ x, h' (lorentz A x) = h x) → ∀ v : T.U.smooth,
    T.U.lor A (T.field V h v) =
      (T.field (T.rot (A,A') V) h' ⟨T.U.lor A v,PoincareRep.lor_mem v.2 A⟩ : T.H)
  poly : ∀ (V : T.L) (ℓ : T.L →ₗ[ℂ] ℂ), ∃ p : MvPolynomial (Bool × Fin 2 × Fin 2) ℂ,
    ∀ A B : SL2, ℓ (T.rot (A,B) V) =
      p.eval fun i => if i.1 then A.1 i.2.1 i.2.2 else B.1 i.2.1 i.2.2

def DerivativeClaim : Prop :=
  ∀ {T : Theory}, Derivatives T →
    ∀ E : T.H → T.U.smooth, Projection T E → ∀ z, Values T E z →
      ∀ μ V, z (T.der μ V) = 0

def VariationClaim : Prop :=
  ∀ {T : Theory}, Variations T →
    ∀ E : T.H → T.U.smooth, Projection T E → ∀ z, Values T E z →
      ∀ a V, z (T.δ a V) = 0 ∧ z (T.δb a V) = 0

def RotationClaim : Prop :=
  ∀ {T : Theory}, Rotations T →
    ∀ E : T.H → T.U.smooth, Projection T E → ∀ z, Values T E z →
      (∀ g V, z (T.rot g V) = z V) ∧ (∀ V ∈ T.nonscalar, z V = 0)

def DimensionClaim : Prop :=
  ∀ {T : Theory} {E : T.H → T.U.smooth} (z : T.L →ₗ[ℂ] (T.H →L[ℂ] T.H)), Values T E z →
    ∀ n : ℕ, ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
      (b : F ≃ₗ[ℂ] T.dim n), ∃ C : ℝ, 0 ≤ C ∧ ∀ v, ‖z (b v)‖ ≤ C * ‖v‖

#print axioms SectorValue.Derivatives
#print axioms SectorValue.Variations
#print axioms SectorValue.Rotations
#print axioms SectorValue.DerivativeClaim
#print axioms SectorValue.VariationClaim
#print axioms SectorValue.RotationClaim
#print axioms SectorValue.DimensionClaim
end SectorValue
