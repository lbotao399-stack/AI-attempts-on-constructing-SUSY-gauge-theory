import LocalBounds.Reciprocal
import LocalBounds.Reflected

/-!
The adjoint of the normalized inverse test carries a minus sign.
The reflected outer profile is divided by the same ray as the first column.
-/
noncomputable section
open MeasureTheory Set Topology Filter Asymptotics
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open UniformGradient Compose Displace.Terms
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500

local notation "lo" => 𝓝[>] (0:ℝ)

open Continuum (Sector Motion Ops Generators Charges)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Continuum.Sector D} {m : Continuum.Motion s}
    {g : Continuum.Generators m} {φ : Continuum.Grading s} {e : ℝ}

variable {L : Finset Chart} {v : ℂ} {ρ : ℝ}

theorem Compose.reflected_inverse_support (hv : v ≠ 0) (p : Probe L) (ρ e : ℝ)
    (k : Momentum) (hk : k ∈ tsupport (reflected (inverseAt hv p ρ e)).f) :
    rayCoordinate p.spinor k ≠ 0 := by
  have h := inverse_support hv p ρ e (-k) (reflected_support _ hk)
  rw [map_neg] at h
  exact neg_ne_zero.mp h

theorem Compose.reflected_inner_formula (hv : v ≠ 0) (p : Probe L)
    (hρ : 0 < ρ) (he : 0 < e) (k : Momentum) :
    -(reflected (innerTest hv p ρ e)).f k = ((e*ρ : ℝ) : ℂ) *
      ((reflected (inverseAt hv p ρ e)).f k * (rayCoordinate p.spinor k : ℂ)⁻¹) := by
  simp only [reflected,inner_formula hv p hρ he,map_neg,map_inv₀,map_mul,
    Complex.ofReal_neg,Complex.conj_ofReal,inv_neg,mul_neg,neg_neg]

theorem Compose.direct_inverse (m : Motion s) (hv : v ≠ 0) (p : Probe L)
    (hρ : 0 < ρ) (he : 0 < e) (Y : Op H) :
    operatorTest m e (innerTest hv p ρ e) Y = transferLine m e Y (fun k =>
      ((e*ρ : ℝ) : ℂ) * ((inverseAt hv p ρ e).f k * (rayCoordinate p.spinor k : ℂ)⁻¹)) := by
  rw [← transfer_line,show (innerTest hv p ρ e).f = _ from funext (inner_formula hv p hρ he)]

theorem Compose.star_inverse (g : Generators m) (hv : v ≠ 0) (p : Probe L)
    (hρ : 0 < ρ) (he : 0 < e) (Y : Op H) :
    -star (operatorTest m e (innerTest hv p ρ e) Y) = transferLine m e (star Y) (fun k =>
      ((e*ρ : ℝ) : ℂ) * ((reflected (inverseAt hv p ρ e)).f k *
        (rayCoordinate p.spinor k : ℂ)⁻¹)) := by
  rw [reflected_test g he,← transfer_line,← map_neg]
  exact congrArg (transferLine m e (star Y)) (funext (reflected_inner_formula hv p hρ he))

#print axioms XuGap.Compose.reflected_inverse_support
#print axioms XuGap.Compose.reflected_inner_formula
#print axioms XuGap.Compose.direct_inverse
#print axioms XuGap.Compose.star_inverse
end XuGap
