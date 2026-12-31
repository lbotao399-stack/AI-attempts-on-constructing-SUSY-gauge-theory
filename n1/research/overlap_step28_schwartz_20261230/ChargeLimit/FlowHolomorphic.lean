import ChargeLimit.FlowLift
import ChargeLimit.FlowDecay

/-! The exponential lies in the translation algebra and is complex
Fréchet differentiable on the full open tube in the operator norm. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex WeakDual
open scoped Topology InnerProductSpace SchwartzMap FourierTransform ContDiff
namespace ChargeLimit.Heat
open Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {R : Rep E} {φ : R.Character} {p : Fin 4 → ℝ} {z : Four}

namespace Forward
variable (hr : Forward R)

open Classical in
def element (hr : Forward R) (z : Four) : R.algebra :=
  if hz : z ∈ future then hr.lift (heat_vanish hz) else 0

lemma element_val (hz : z ∈ future) (φ : R.Character) :
    φ (hr.element z) = signal R (heatSymbol z) φ := by
  rw [element,dif_pos hz,hr.character]

def slope (hr : Forward R) (hz : z ∈ future) : Four →ₗ[ℂ] R.algebra where
  toFun h := hr.lift (derivative_vanish hz h)
  map_add' h v := by
    refine same_characters fun φ => ?_
    rw [map_add,hr.character,hr.character,hr.character]
    by_cases hs : Live φ
    · rw [hs.signal_eq,hs.signal_eq,hs.signal_eq]
      simp only [derivativeSymbol,oscillation_add,mul_add]
    simp [silent hs]
  map_smul' c h := by
    refine same_characters fun φ => ?_
    rw [RingHom.id_apply,map_smul,hr.character,hr.character]
    by_cases hs : Live φ
    · rw [hs.signal_eq,hs.signal_eq,derivativeSymbol,oscillation_smul,
        derivativeSymbol,smul_eq_mul,mul_left_comm]
    simp [silent hs]

def differential (hr : Forward R) (hz : z ∈ future) : Four →L[ℂ] R.algebra :=
  (hr.slope hz).toContinuousLinearMap

lemma differential_val (hz : z ∈ future) (h : Four) (φ : R.Character) :
    φ (hr.differential hz h) = signal R (derivativeSymbol z h) φ :=
  hr.character (derivative_vanish hz h) φ

theorem quadratic (hz : z ∈ future) (h : Four) (hh : z+h ∈ future) {d : ℝ} (hd : 0 < d)
    (ha : d ≤ rate z) (hb : d ≤ rate (z+h)) :
    ‖hr.element (z+h) - hr.element z - hr.differential hz h‖ ≤
      48 * (2 / d^2) * ‖h‖^2 := by
  refine character_norm (by positivity) fun φ => ?_
  rw [map_sub,map_sub,hr.element_val hh,hr.element_val hz,hr.differential_val]
  by_cases hl : Live φ
  · rw [hl.signal_eq,hl.signal_eq,hl.signal_eq]
    exact symbol_quadratic (hl.allowed hr) z h hd ha hb
  simp only [silent hl,sub_zero,norm_zero]
  positivity

theorem deriv (hz : z ∈ future) : HasFDerivAt hr.element (hr.differential hz) z := by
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
  refine (hr.quadratic hz h hh hd hm.le (le_of_lt hh')).trans ?_
  rw [pow_two ‖h‖,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_of_lt hε) (norm_nonneg _)

theorem analytic : DifferentiableOn ℂ hr.element future :=
  fun _ hz => (hr.deriv hz).differentiableAt.differentiableWithinAt

end Forward
end ChargeLimit.Heat
