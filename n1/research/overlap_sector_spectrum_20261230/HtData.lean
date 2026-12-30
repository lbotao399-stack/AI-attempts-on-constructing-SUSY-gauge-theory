import CyClaim
import RkHeatClaim

/-! Coefficients and scalar short-distance comparisons for the GoT heat kernel. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
open GoT GoT.Theory ChiralValues
namespace SectorHeat
variable {T : Theory} {X : Type} [MeasurableSpace X] {μ : Measure X}

def propagate (B : T.U.BorelCalculus) (a : ℕ → ℝ) (t : ℝ) (q : ℕ) : T.H →L[ℂ] T.H :=
  B.read (heat (t * a q))

def coefficient (U : Lp ℂ 2 μ →ₗᵢ[ℂ] T.H) (Y : T.H) (x : X) : ℂ :=
  U.toContinuousLinearMap.adjoint Y x

/-- Only scalar limits. The free comparison measure is finite on the forward cone.
Its zero-momentum mass is the squared modulus of the free vacuum coefficient. -/
def ScalarUV (B : T.U.BorelCalculus) (a : ℕ → ℝ) (Y : ℕ → T.H) (z : ℂ) : Prop :=
  Tendsto (fun q => ⟪(T.Ω : T.H), Y q⟫_ℂ) atTop (𝓝 z) ∧
  ∃ ν : Measure E4, IsFiniteMeasure ν ∧ ν forwardConeᶜ = 0 ∧
    ν.real {0} = ‖z‖ ^ 2 ∧
    ∀ t, 0 ≤ t → Tendsto (fun q => ⟪Y q, propagate B a t q (Y q)⟫_ℂ)
      atTop (𝓝 (∫ p, heat t p ∂ν))

def Compared (U : Lp ℂ 2 μ →ₗᵢ[ℂ] T.H) (B : T.U.BorelCalculus)
    (a : ℕ → ℝ) (f : ℕ → X → ℂ) (z : ℂ) : Prop :=
  ∃ Y, ScalarUV B a Y z ∧ ∀ q, f q =ᵐ[μ] coefficient (T := T) U (Y q)

#print axioms SectorHeat.propagate
#print axioms SectorHeat.coefficient
#print axioms SectorHeat.ScalarUV
#print axioms SectorHeat.Compared
end SectorHeat
