import ChargeLimit.ClosedMomenta

/-! Norm-holomorphic exponential on the compactified cone.
On every slice the value at infinity is zero. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex WeakDual
open scoped Topology InnerProductSpace SchwartzMap FourierTransform ContDiff
namespace ChargeLimit.Heat
open Spectral
open Topology

namespace ConeSymbols
variable {z w : Four}

abbrev Symbols := C(CompactMomenta,ℂ)

open Classical in
def wave (z : Four) : Symbols :=
  if hz : z ∈ future then ⟨spectrumValue (heatSymbol z),(heat_vanish hz).continuous_value⟩ else 0

theorem value (hz : z ∈ future) (q : CompactMomenta) :
    wave z q = spectrumValue (heatSymbol z) q := by rw [wave,dif_pos hz]; rfl

theorem norm (hz : z ∈ future) : ‖wave z‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun q => ?_
  rw [value hz]
  induction q using OnePoint.rec with
  | infty => exact norm_zero.le.trans zero_le_one
  | coe p => simpa [spectrumValue] using heatSymbol_bound p.property (rate_pos hz).le

theorem mul (hz : z ∈ future) (hw : w ∈ future) : wave (z+w) = wave z * wave w := by
  apply ContinuousMap.ext
  intro q
  rw [ContinuousMap.mul_apply,value hz,value hw,value (future_add_mem hz hw)]
  induction q using OnePoint.rec with
  | infty => exact (zero_mul _).symm
  | coe p =>
    change heatSymbol (z+w) (freq p.val) = heatSymbol z (freq p.val) * heatSymbol w (freq p.val)
    rw [heatSymbol,oscillation_add,exp_add]
    rfl

def slope (hz : z ∈ future) : Four →ₗ[ℂ] Symbols where
  toFun h := ⟨spectrumValue (derivativeSymbol z h),(derivative_vanish hz h).continuous_value⟩
  map_add' h v := by
    apply ContinuousMap.ext
    intro q
    change spectrumValue (derivativeSymbol z (h+v)) q =
      spectrumValue (derivativeSymbol z h) q + spectrumValue (derivativeSymbol z v) q
    induction q using OnePoint.rec <;> simp [spectrumValue,derivativeSymbol,oscillation_add,mul_add]
  map_smul' c h := by
    apply ContinuousMap.ext
    intro q
    change spectrumValue (derivativeSymbol z (c • h)) q = c * spectrumValue (derivativeSymbol z h) q
    induction q using OnePoint.rec <;> simp [spectrumValue,derivativeSymbol,oscillation_smul,mul_left_comm]

def derivative (hz : z ∈ future) : Four →L[ℂ] Symbols :=
  (slope hz).toContinuousLinearMap

lemma derivative_val (hz : z ∈ future) (h : Four) (q : CompactMomenta) :
    derivative hz h q = spectrumValue (derivativeSymbol z h) q := rfl

theorem quadratic (hz : z ∈ future) (h : Four) (hh : z+h ∈ future) {d : ℝ} (hd : 0 < d)
    (ha : d ≤ rate z) (hb : d ≤ rate (z+h)) :
    ‖wave (z+h) - wave z - derivative hz h‖ ≤ 48 * (2 / d^2) * ‖h‖^2 := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun q => ?_
  rw [ContinuousMap.sub_apply,ContinuousMap.sub_apply,value hz,value hh,derivative_val]
  induction q using OnePoint.rec with
  | infty =>
    change ‖(0:ℂ) - 0 - 0‖ ≤ _
    rw [sub_zero,sub_zero,norm_zero]
    positivity
  | coe p => exact symbol_quadratic p.property z h hd ha hb

theorem differentiable : DifferentiableOn ℂ wave future := by
  intro z hz
  suffices HasFDerivAt wave (derivative hz) z from this.differentiableAt.differentiableWithinAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε he
  let d := rate z / 2
  have hd : 0 < d := half_pos (rate_pos hz)
  have hm : d < rate z := half_lt_self (rate_pos hz)
  have ht : Tendsto (fun h : Four => z+h) (𝓝 0) (𝓝 z) := by
    simpa using (tendsto_id (x:=𝓝 (0:Four))).const_add z
  have hu : Tendsto (fun h : Four => 48 * (2 / d^2) * ‖h‖) (𝓝 0) (𝓝 0) := by
    simpa using! ((continuous_const.mul continuous_norm :
      Continuous fun h : Four => 48 * (2 / d^2) * ‖h‖).tendsto 0)
  filter_upwards [ht.eventually (future_open.mem_nhds hz),hu.eventually (gt_mem_nhds he),
    ((rate_continuous.tendsto z).comp ht).eventually (lt_mem_nhds hm)] with h hh hε hh'
  refine (quadratic hz h hh hd hm.le (le_of_lt hh')).trans ?_
  rw [pow_two ‖h‖,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_of_lt hε) (norm_nonneg _)

end ConeSymbols
end ChargeLimit.Heat
