import GoT.Defs

/-!
# Positive Euclidean time, the full joint spectrum and the vacuum
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex
namespace EuclideanEnergy
variable {T : Theory}

def axis : E4 := EuclideanSpace.single 0 1

def Kernel (T : Theory) (B : ℝ → T.H →L[ℂ] T.H) (w v : T.H) (z : ℂ) : ℂ :=
  ⟪w,B z.im (T.U.trans (z.re • axis) v)⟫_ℂ

structure Continuation (T : Theory) (B : ℝ → T.H →L[ℂ] T.H) : Prop where
  contraction : ∀ t, 0 < t → ∀ v, ‖B t v‖ ≤ ‖v‖
  boundary : ∀ v, Tendsto (fun t => B t v) (𝓝[>] (0 : ℝ)) (𝓝 v)
  dense : ∃ W : Set T.H, Dense W ∧
    ∀ w ∈ W, ∀ v ∈ W, DifferentiableOn ℂ (Kernel T B w v) {z | 0 < z.im}

def PositiveClaim : Prop :=
  ∀ {T : Theory}, (∀ v : T.U.smooth, 0 ≤ (⟪(v : T.H),(T.U.P 0 v : T.H)⟫_ℂ).re) →
    T.U.SpectrumIn forwardCone

def SpectrumClaim : Prop :=
  ∀ {T : Theory} {B : ℝ → T.H →L[ℂ] T.H}, Continuation T B →
    (∀ v : T.U.smooth, 0 ≤ (⟪(v : T.H),(T.U.P 0 v : T.H)⟫_ℂ).re) ∧
    T.U.SpectrumIn forwardCone

def VacuumClaim : Prop :=
  ∀ {T : Theory} {B : ℝ → T.H →L[ℂ] T.H}, Continuation T B →
    ∀ v : T.U.smooth, (∀ t, 0 < t → B t v = (v : T.H)) →
    ∀ x, T.U.trans x v = (v : T.H)

#print axioms EuclideanEnergy.axis
#print axioms EuclideanEnergy.Kernel
#print axioms EuclideanEnergy.Continuation
#print axioms EuclideanEnergy.PositiveClaim
#print axioms EuclideanEnergy.SpectrumClaim
#print axioms EuclideanEnergy.VacuumClaim
end EuclideanEnergy
