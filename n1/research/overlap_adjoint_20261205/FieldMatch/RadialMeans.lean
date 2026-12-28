import RadialProducts
import TraceDiagonal

/-! # Diagonal averages inside the open time half-space -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

open Metric Compose
open Continuum (Ops Sector Motion Generators Charges PointFamily)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {s : Sector J.resolution.smooth}
    {d e r : ℝ} {z : ℂ} {X Y : Ops J.resolution.smooth}
    {G : Module.End ℂ J.resolution.smooth}
local notation "Oph" => H →L[ℂ] H

open UniformGradient
variable {w : Momentum} {f : Momentum → ℂ} {a b : ℂ}

/-- The probability law can depend on the vector, the tolerance and the word.
Only the support and the scalar reading are constrained. -/
def radial_mean (w : Momentum) (f : Momentum → ℂ) (a : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ μ : Measure Momentum, IsProbabilityMeasure μ ∧
    (∀ᵐ u ∂μ, 0 < u 0 ∧ dist u w < ε) ∧ Integrable f μ ∧
    dist a (∫ u, f u ∂μ) < ε

theorem radial_mean.unique (h : radial_mean w f a)
    (lim : Tendsto f (𝓝[{u : Momentum | 0 < u 0}] w) (𝓝 b)) : a = b := by
  by_contra ne
  have hp := dist_pos.mpr ne
  obtain ⟨δ,hδ,r⟩ := Metric.tendsto_nhdsWithin_nhds.mp lim (dist a b / 2) (by positivity)
  obtain ⟨μ,hμ,hs,hi,ha⟩ := h (min δ (dist a b / 2)) (by positivity)
  haveI := hμ
  have ub : ∀ᵐ u ∂μ, ‖f u - b‖ ≤ dist a b / 2 := by
    filter_upwards [hs] with u hu
    rw [← dist_eq_norm]
    exact (r hu.1 (lt_min_iff.mp hu.2).1).le
  have e := norm_integral_le_of_norm_le_const ub
  rw [integral_sub hi (integrable_const b),integral_const,show μ.real univ = 1 by simp [measureReal_def],one_smul,mul_one,
    ← dist_eq_norm] at e
  linarith [dist_triangle a (∫ u, f u ∂μ) b, (lt_min_iff.mp ha).2]

def radial_diagonal (D : Submodule ℂ H) (w : Momentum) (A : Momentum → Op H)
    (B : Op H) : Prop :=
  ∀ x : D, radial_mean w (fun u => ⟪(x:H), A u x⟫_ℂ) ⟪(x:H),B x⟫_ℂ

theorem radial_identify {D : Submodule ℂ H} (s : Sector D)
    {A : Momentum → Op H} {B C : Op H}
    (h : radial_diagonal D w A B)
    (lim : Tendsto A (𝓝[{u : Momentum | 0 < u 0}] w) (𝓝 C)) : B = C := by
  apply sub_eq_zero.mp
  apply smooth_diagonal s
  intro x
  rw [ContinuousLinearMap.sub_apply,inner_sub_right,sub_eq_zero]
  exact (h x).unique (((innerSL ℂ (x:H)).comp
    (ContinuousLinearMap.apply ℂ H (x:H))).continuous.continuousAt.tendsto.comp lim)

#print axioms XuGap.EnergyUnits.radial_mean.unique
#print axioms XuGap.EnergyUnits.radial_identify

end EnergyUnits
end XuGap
