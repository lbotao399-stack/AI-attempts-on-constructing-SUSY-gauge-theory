import PhysicalComparison.Predictor

/-! On the compact single-link group a continuous parameter derivative is locally uniformly bounded. Exchange the derivative under the original probability Haar integral. -/
namespace XuGap.WilsonMoment
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 (chord chord_sq physicalUnitNorm)
open ActualNativeQuaternionChord851 (relativeTraceDot)
open ActualRepairCompactAngle851 (unitQuat unitQuat_fund quat)
open BlockNoise (weight normalizer weight_cont)
open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator
variable (t : ℝ)

theorem integrable {f : SU2 → ℝ} (hf : Continuous f) : Integrable f gaugeHaar :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem exchange {f g : ℝ → SU2 → ℝ} (hf : ∀ s, Continuous (f s))
    (hg : Continuous (Function.uncurry g))
    (hd : ∀ u s, HasDerivAt (fun x => f x u) (g s u) s) :
    HasDerivAt (fun x => ∫ u, f x u ∂gaugeHaar) (∫ u, g t u ∂gaugeHaar) t := by
  let s := Set.Icc (t-1) (t+1)
  have hs : s ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a:=t-1) (b:=t+1)).prod (isCompact_univ (X:=SU2))
    ).exists_bound_of_continuousOn hg.continuousOn
  have h : Continuous (g t) := hg.comp (continuous_const.prodMk continuous_id)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=f) (F':=g) (bound:=fun _ => C) hs
    (Eventually.of_forall fun x => (hf x).aestronglyMeasurable)
    (integrable (hf t)) h.aestronglyMeasurable
    (Eventually.of_forall fun u x hx => hC (x,u) ⟨hx,Set.mem_univ u⟩)
    (integrable_const _) (Eventually.of_forall fun u x _ => hd u x)).2

end
end XuGap.WilsonMoment
#print axioms XuGap.WilsonMoment.integrable
#print axioms XuGap.WilsonMoment.exchange
