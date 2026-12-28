import SpinGrid

/-! # Compact Haar averages of vectors strictly inside the energy band -/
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


def spinSmear (T : SL2 → H ≃ₗᵢ[ℂ] H) (x : H) (f : SpinGrid → ℝ) :=
  ∫ g : SL2, f (spinGrid g) • T g x ∂Measure.haar

def spinTestVector (J : JointSpectrum H) (T : SL2 → H ≃ₗᵢ[ℂ] H) (e : ℝ) (x : H) : Prop :=
  ∃ (u : H) (d : ℝ) (f : SpinGrid → ℝ), 0 < d ∧ d < e ∧
    ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    (∀ g, spinGrid g ∈ tsupport f → J.cut d (T g u) = T g u) ∧
    x = spinSmear T u f

theorem spinGrid_compact (hf : HasCompactSupport f) :
    HasCompactSupport (fun g => f (spinGrid g)) := by
  refine (spinGrid_precompact hf).of_isClosed_subset (isClosed_tsupport _) ?_
  apply closure_minimal _ (IsClosed.preimage spinGrid_cont (isClosed_tsupport _))
  intro g hg
  exact subset_closure (show spinGrid g ∈ Function.support f from hg)

omit [CompleteSpace H] in
theorem spinSmear_integrable (strong : ∀ v, Continuous (fun h => T h v))
    (x : H) (hf : Continuous f) (hk : HasCompactSupport f) :
    Integrable (fun g => f (spinGrid g) • T g x) (Measure.haar : Measure SL2) :=
  ((hf.comp spinGrid_cont).smul (strong x)).integrable_of_hasCompactSupport
    (spinGrid_compact hk).smul_right

theorem spinSmear_shift (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v)) (x : H) (hf : Continuous f)
    (hk : HasCompactSupport f) (h : SL2) :
    T h (spinSmear T x f) =
      ∫ g : SL2, f (spinGrid (h⁻¹*g)) • T g x ∂Measure.haar := by
  let U := (T h).toLinearIsometry.toContinuousLinearMap
  change U (∫ g : SL2, f (spinGrid g) • T g x ∂Measure.haar) = _
  rw [← U.integral_comp_comm (spinSmear_integrable strong x hf hk),
    ← integral_mul_left_eq_self (μ := Measure.haar)
      (fun g : SL2 => f (spinGrid (h⁻¹*g)) • T g x) h]
  apply integral_congr_ae
  filter_upwards with g
  rw [← Complex.coe_smul,map_smul,Complex.coe_smul,inv_mul_cancel_left,mul]
  rfl

theorem spinTest_cut (strong : ∀ v, Continuous (fun h => T h v)) (a : spinTestVector J T e x) :
    ∃ d, 0 < d ∧ d < e ∧ J.cut d x = x := by
  obtain ⟨v,b,f,hb,he,hf,hk,hs,rfl⟩ := a
  refine ⟨b,hb,he,?_⟩
  unfold spinSmear
  rw [← (J.cut b).integral_comp_comm (spinSmear_integrable strong v hf.continuous hk)]
  apply integral_congr_ae
  filter_upwards with g
  by_cases h : f (spinGrid g) = 0
  · simp [h]
  rw [← Complex.coe_smul,map_smul,hs g (subset_closure h)]

#print axioms XuGap.EnergyUnits.spinGrid_compact
#print axioms XuGap.EnergyUnits.spinSmear_integrable
#print axioms XuGap.EnergyUnits.spinSmear_shift
#print axioms XuGap.EnergyUnits.spinTest_cut

end EnergyUnits
end XuGap
