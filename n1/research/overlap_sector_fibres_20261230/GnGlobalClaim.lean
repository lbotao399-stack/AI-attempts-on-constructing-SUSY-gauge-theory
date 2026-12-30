import GnFamilyClaim

/-!
# The Hilbert completion of finite sums of continuous polynomial sections
-/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open SectorSpectrum SectorGNS
namespace SectorIntegral
variable {T : Theory} {X : Type} [TopologicalSpace X]

/-- A formal finite sum of products of continuous functions with polynomial vectors. -/
abbrev Code (T : Theory) (X : Type) [TopologicalSpace X] :=
  (C(X,ℂ) × localPoly T) →₀ ℂ

def basic (f : C(X,ℂ)) (A : localPoly T) : Code T X := Finsupp.single (f,A) 1

def evaluate (Q : X → Fiber T) (x : X) :
    letI := (Q x).normed
    letI := (Q x).inner
    Code T X →ₗ[ℂ] (Q x).H :=
  letI := (Q x).normed
  letI := (Q x).inner
  Finsupp.linearCombination ℂ (fun a => a.1 x • (Q x).read a.2)

def coeff (Q : X → Fiber T) (u v : Code T X) (x : X) : ℂ :=
  letI := (Q x).normed
  letI := (Q x).inner
  ⟪evaluate Q x u,evaluate Q x v⟫_ℂ

def length (Q : X → Fiber T) (u : Code T X) (x : X) : ℝ :=
  letI := (Q x).normed
  ‖evaluate Q x u‖

def mulCode (T : Theory) (f : C(X,ℂ)) : Module.End ℂ (Code T X) :=
  Finsupp.lmapDomain ℂ ℂ (fun a => (f * a.1,a.2))

structure Bundle (T : Theory) (X : Type) [TopologicalSpace X] where
  H : Type
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  read : Code T X →ₗ[ℂ] H
  dense : DenseRange read
  U : H ≃ₗᵢ[ℂ] T.H
  mult : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)

def Law (T : Theory) [MeasurableSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ))
    (μ : Measure X) (Q : X → Fiber T) (L : Bundle T X) : Prop :=
  letI := L.normed
  letI := L.inner
  letI := L.complete
  (∀ u v, Continuous (coeff Q u v)) ∧
  (∀ u, Continuous (length Q u)) ∧
  (∀ u v, ⟪L.read u,L.read v⟫_ℂ = ∫ x, coeff Q u v x ∂μ) ∧
  (∀ u, ‖L.read u‖^2 = ∫ x, length Q u x ^ 2 ∂μ) ∧
  (∀ u, L.read u = 0 ↔ ∀ x, letI := (Q x).normed
    evaluate Q x u = 0) ∧
  (∀ f u x, letI := (Q x).normed
    letI := (Q x).inner
    evaluate Q x (mulCode T f u) = f x • evaluate Q x u) ∧
  (∀ (A : localPoly T) (f : C(X,ℂ)), L.U (L.read (basic f A)) =
    (g.symm f).val (A.val T.Ω : T.H)) ∧
  (∀ f u, L.mult f (L.read u) = L.read (mulCode T f u)) ∧
  (∀ f z, L.U (L.mult f z) = (g.symm f).val (L.U z)) ∧
  ∀ f, ‖L.mult f‖ = ‖(g.symm f).val‖

def GlobalClaim : Prop :=
  ∀ {T : Theory} {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)}
    (g : S ≃⋆ₐ[ℂ] C(X,ℂ)) {μ : Measure X},
    Seed T → AlgebraOf T S → Readout T g μ → ∀ Q, Sections T g μ Q →
      ∃ L, Law T g μ Q L

#print axioms SectorIntegral.Code
#print axioms SectorIntegral.basic
#print axioms SectorIntegral.evaluate
#print axioms SectorIntegral.coeff
#print axioms SectorIntegral.length
#print axioms SectorIntegral.mulCode
#print axioms SectorIntegral.Bundle
#print axioms SectorIntegral.Law
#print axioms SectorIntegral.GlobalClaim
end SectorIntegral
