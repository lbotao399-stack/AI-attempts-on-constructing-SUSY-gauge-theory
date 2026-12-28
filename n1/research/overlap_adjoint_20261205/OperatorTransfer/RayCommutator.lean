import BandOrders
import ProbeControl
import LocalBounds.TestVariations
import LocalBounds.BracketBounds

/-!
# The inverse derivative on both external legs

The Fourier factor i cancels the i in rayWeights. The inverse
coordinate is used only where the original probe is nonzero.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}
    {r c e : ℝ}
local notation "OpH" => H →L[ℂ] H

open Compose UniformGradient
variable {g : Generators m} {φ : Grading s} {z : Z} {v : ℂ} {I : Finset UniformGradient.Chart}
    {ρ u M R : ℝ} {d : ℕ} {W : ℕ → Ops D}

def cutDirection (g : Generators m) (he : 0 ≤ e) (z : Z) : OpH :=
  ∑ i, (direction z i : ℂ) • s.right he (g.π i)

theorem cut_momentum (q : Charges g φ) (hz : det z (perp z) = 1) (he : 0 ≤ e) :
    let S := rayAlgebra q.physical hz
    S.cutQ q.cut he 0 * S.cutBar q.cut he 0 + S.cutBar q.cut he 0 * S.cutQ q.cut he 0 =
      (2:ℂ) • cutDirection g he z := by
  intro S
  ext x
  rw [S.cut_mixed]
  dsimp only [S]
  rw [ray_translation]
  simp only [cutDirection,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,
    vectorGenerator,LinearMap.sum_apply,LinearMap.smul_apply,Submodule.coe_sum]
  rfl

theorem cut_partial (g : Generators m) (he : 0 ≤ e) (z : Z) (Y : OpH) :
    partialSum g he (rayWeights z) Y =
      Complex.I • (cutDirection g he z * Y - Y * cutDirection g he z) := by
  rw [cutDirection,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mul_assoc,mul_smul_comm,← smul_sub,smul_smul,rayWeights,mul_comm]

theorem inverse_derivative (g : Generators m) (hv : v ≠ 0) (p : Probe I)
    (he : 0 < e) (hρ : 0 < ρ) (Y : OpH) :
    let X := operatorTest m e (innerTest hv p ρ e) Y
    cutDirection g he.le p.spinor * X - X * cutDirection g he.le p.spinor =
      (↑(e*ρ) : ℂ) • operatorTest m e (inverseAt hv p ρ e) Y := by
  dsimp only
  apply smul_right_injective (OpH) Complex.I_ne_zero
  dsimp only
  rw [← cut_partial,transfer_derivative g he,← transfer_line m e Y,
    ← map_smul (transferLine m e Y) (↑(e*ρ) : ℂ) (inverseAt hv p ρ e).f]
  apply congrArg (fun f => Complex.I • transferLine m e Y f)
  funext k
  rw [inner_formula hv p hρ he,Pi.smul_apply,smul_eq_mul]
  by_cases hk : (inverseAt hv p ρ e).f k = 0
  · simp only [hk,zero_mul,mul_zero]
  have hs : k ∈ tsupport (inverseAt hv p ρ e).f :=
    subset_closure (s := Function.support (inverseAt hv p ρ e).f) hk
  have hn := Complex.ofReal_ne_zero.mpr (inverse_support hv p ρ e k hs)
  rw [mul_assoc,mul_assoc,inv_mul_cancel₀ hn,mul_one]

theorem unscaled_orders (q : Charges g φ) (hv : v ≠ 0) (p : Probe I)
    (he : 0 < e) (hρ : 0 < ρ) (h : wholeBounds s W M d) :
    let Q := rayOp q p.spinor
    e*ρ*‖operatorTest m e (inverseAt hv p ρ e) (wordValue s W e)‖ ≤
      2*√e*(‖operatorTest m e (innerTest hv p ρ e) (wordValue s (wordBracket Q W) e)‖ +
        ‖operatorTest m e (innerTest hv p ρ e) (wordValue s (wordBracket Q.dagger W) e)‖) := by
  let S := rayAlgebra q.physical (companion p)
  obtain ⟨ha,hb⟩ := S.op_norm q.cut he.le 0
  exact SpatialInsertion.two_orders he hρ ha hb (cut_momentum q (companion p) he.le)
    (test_variations q (companion p) he _ (ray_limits q (companion p) h he))
    (inverse_derivative g hv p he hρ _)

#print axioms XuGap.EnergyUnits.cut_momentum
#print axioms XuGap.EnergyUnits.cut_partial
#print axioms XuGap.EnergyUnits.inverse_derivative
#print axioms XuGap.EnergyUnits.unscaled_orders
end EnergyUnits
end XuGap
