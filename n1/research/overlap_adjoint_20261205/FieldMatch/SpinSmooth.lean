import SpinDominated

/-! # Infinitesimal spin action preserves the strict energy band -/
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



theorem spinSmear_deriv (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v)) (x : H)
    (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hc : Continuous c) (h₀ : c 0 = 1) (hp : ContDiff ℝ 1 (spinPath c)) :
    HasDerivAt (fun t => T (c t) (spinSmear T x f))
      (spinSmear T x (spinTangent f (deriv (spinPath c) 0))) 0 := by
  obtain ⟨b,hb,hb'⟩ := spinPath_bound hf hk hc hp strong x
  let F := fun t g => f (spinGrid ((c t)⁻¹ * g)) • T g x
  let U := fun t g => spinPathSlope f c t g • T g x
  have hF (t : ℝ) : Continuous (F t) := by
    exact (hf.continuous.comp (spinGrid_cont.comp
      (continuous_const.mul continuous_id))).smul (strong x)
  have hU : Continuous (U 0) :=
    ((spinPathSlope_cont hf hc hp).comp (continuous_const.prodMk continuous_id)).smul (strong x)
  have hi : Integrable (F 0) (Measure.haar : Measure SL2) := by
    simp only [F,h₀,inv_one,one_mul]
    exact spinSmear_integrable strong x hf.continuous hk
  have hd : ∀ g, ∀ t ∈ ball (0:ℝ) 1, HasDerivAt (fun s => F s g) (U t g) t := by
    intro g t _
    exact (spinPathSlope_deriv hf hp t g).smul_const (T g x)
  have a := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := U)
    zero_lt_one (Eventually.of_forall fun t => (hF t).aestronglyMeasurable) hi
    hU.aestronglyMeasurable (ae_of_all _ hb') hb (ae_of_all _ hd)).2
  simp only [U,spinPathSlope_start h₀] at a
  simp_rw [spinSmear_shift mul strong x hf.continuous hk]
  exact a

theorem spinTest_deriv (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v)) (a : spinTestVector J T e x)
    (hc : Continuous c) (h₀ : c 0 = 1) (hp : ContDiff ℝ 1 (spinPath c)) :
    ∃ y, spinTestVector J T e y ∧ HasDerivAt (fun t => T (c t) x) y 0 := by
  obtain ⟨v,d,u,hd,he,hf,hk,hs,rfl⟩ := a
  refine ⟨_,?_,spinSmear_deriv mul strong v hf hk hc h₀ hp⟩
  let z := deriv (spinPath c) 0
  have inc := spinTangent_support u z
  exact ⟨v,d,spinTangent u z,hd,he,spinTangent_smooth hf z,
    IsCompact.of_isClosed_subset hk (isClosed_tsupport _) inc,fun g h => hs g (inc h),rfl⟩

#print axioms XuGap.EnergyUnits.spinSmear_deriv
#print axioms XuGap.EnergyUnits.spinTest_deriv

end EnergyUnits
end XuGap
