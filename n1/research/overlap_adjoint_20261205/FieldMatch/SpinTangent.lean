import SpinCarry
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Derivatives of translated matrix test functions -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}

set_option maxHeartbeats 400000
open Metric Compose Matrix UniformGradient
open scoped MatrixGroups ContDiff
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
open scoped Pointwise
variable {J : JointSpectrum H} {d e : ℝ} {x y : H}
    {T : SL2 → H ≃ₗᵢ[ℂ] H} {f : SpinGrid → ℝ} {c : ℝ → SL2}



def spinTangent (f : SpinGrid → ℝ) (a : SpinGrid) (x : SpinGrid) :=
  fderiv ℝ f x (spinGridMul a x)

theorem spinTangent_smooth (hf : ContDiff ℝ ∞ f) (a : SpinGrid) :
    ContDiff ℝ ∞ (spinTangent f a) :=
  (hf.fderiv_right (by simp : ∞ + 1 ≤ ∞)).clm_apply (spinGridMul a).contDiff

theorem spinTangent_support (f : SpinGrid → ℝ) (a : SpinGrid) :
    tsupport (spinTangent f a) ⊆ tsupport f := by
  refine Subset.trans (closure_mono ?_) (tsupport_fderiv_subset ℝ (f := f))
  intro x h hx
  exact h (by simp [spinTangent,hx])

def spinPath (c : ℝ → SL2) (t : ℝ) := spinGrid (c t)⁻¹

def spinPathSlope (f : SpinGrid → ℝ) (c : ℝ → SL2) (t : ℝ) (g : SL2) :=
  fderiv ℝ f (spinGrid ((c t)⁻¹ * g)) (spinGridMul (deriv (spinPath c) t) (spinGrid g))

theorem spinPathSlope_cont (hf : ContDiff ℝ ∞ f) (hc : Continuous c)
    (hp : ContDiff ℝ 1 (spinPath c)) :
    Continuous (fun z : ℝ × SL2 => spinPathSlope f c z.1 z.2) := by
  refine ((hf.continuous_fderiv (by simp)).comp
    (spinGrid_cont.comp ((hc.comp continuous_fst).inv.mul continuous_snd))).clm_apply ?_
  exact (spinGridMul.continuous.comp ((hp.continuous_deriv le_rfl).comp continuous_fst)).clm_apply
    (spinGrid_cont.comp continuous_snd)

theorem spinPathSlope_deriv (hf : ContDiff ℝ ∞ f) (hp : ContDiff ℝ 1 (spinPath c))
    (t : ℝ) (g : SL2) :
    HasDerivAt (fun s => f (spinGrid ((c s)⁻¹ * g))) (spinPathSlope f c t g) t := by
  have a := (hp.differentiable le_rfl t).hasDerivAt
  have b := (spinGridMul.flip (spinGrid g)).hasFDerivAt.comp_hasDerivAt t a
  exact ((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t b

theorem spinPathSlope_start (h : c 0 = 1) (f : SpinGrid → ℝ) (g : SL2) :
    spinPathSlope f c 0 g =
      spinTangent f (deriv (spinPath c) 0) (spinGrid g) := by
  simp [spinPathSlope,h,spinTangent]

#print axioms XuGap.EnergyUnits.spinTangent_smooth
#print axioms XuGap.EnergyUnits.spinTangent_support
#print axioms XuGap.EnergyUnits.spinPathSlope_cont
#print axioms XuGap.EnergyUnits.spinPathSlope_deriv
#print axioms XuGap.EnergyUnits.spinPathSlope_start

end EnergyUnits
end XuGap
