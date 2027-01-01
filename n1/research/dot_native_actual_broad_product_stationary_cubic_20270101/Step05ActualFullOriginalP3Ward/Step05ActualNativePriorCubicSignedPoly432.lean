import Step05ActualNativePriorCubicPolySmooth432
import Step05ActualNativeFineMultivarScalarSmooth432
import Mathlib.Analysis.Analytic.CPolynomial

/-! Actual original inherited cubic C3 bank, complete signed average.
Numbered physical leaf multilinearity and absolute bank coefficients
give differentiability on every original finite fine field. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Topology
variable (N:ℕ+)
local instance priorCubicSignedPolyN:NeZero N.val:=⟨N.ne_zero⟩
local notation "V" => RawTopPhysicalPotential432 N.val

theorem rawTopNativePriorCubicSignedPolynomialDifferentiable432(bank:RawTopDirectC3Bank432)
    (hAbs:∀f c,Summable (fun z:Fin 2→LiftVector=>|bank z f c|))
    (cut center:RawTopOrdinaryCoordinate432 N):
    Differentiable ℝ (rawTopDirectC3Leading432 N cut center bank):=by
  have hc(h:RawTopOrdinarySignedChannel432):Differentiable ℝ
      (fun A:V=>rawTopDirectC3ChannelLeading432 N bank (rawTopOrdinarySignedPotential432 N cut center h A)):=by
    let L:=rawTopNativeSignedFinePotentialCLM432 N cut center h
    exact (rawTopNativePriorCubicChannelDifferentiable432 N bank hAbs).comp L.differentiable
  have hSum:Differentiable ℝ (fun u:V=>∑h:RawTopOrdinarySignedChannel432,
      rawTopDirectC3ChannelLeading432 N bank (rawTopOrdinarySignedPotential432 N cut center h u)):=
    Differentiable.fun_sum (fun h _=>hc h)
  unfold rawTopDirectC3Leading432
  simpa only [div_eq_mul_inv] using hSum.mul_const ((Fintype.card RawTopOrdinarySignedChannel432:ℝ)⁻¹)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorCubicSignedPolynomialDifferentiable432
