import XuGap.CartesianComplete

/-! Finite sums of exponentially small scalar coefficients times fixed algebraic fields. No norm is needed on the field space. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped Classical
variable {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
def exponentialTail (f : ℝ → ℂ) : Prop :=
  ∃ b δ : ℝ, 0 < δ ∧ ∀ᶠ t in atTop, ‖f t‖ ≤ b * Real.exp (-δ*t)

theorem tail_limit {f : ℝ → ℂ} (h : exponentialTail f) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨b,δ,hd,hb⟩ := h
  have z : Tendsto (fun t : ℝ => -δ * t) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hd)).mpr tendsto_id
  have e := (Real.tendsto_exp_atBot.comp z).const_mul b
  rw [mul_zero] at e
  exact squeeze_zero_norm' hb e

theorem radius_tail {f : ℝ → ℂ} (h : exponentialTail f) :
    exponentialTail (fun t => radiusC t * f t) := by
  obtain ⟨b,δ,hd,hb⟩ := h
  refine ⟨b,δ,hd,?_⟩
  filter_upwards [hb,eventually_ge_atTop (0:ℝ)] with t ht h0
  rw [norm_mul]
  have r : ‖radiusC t‖ ≤ 1 := by
    rw [radiusC,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr h0)
  exact (mul_le_of_le_one_left (norm_nonneg _) r).trans ht

def decayingSpan (V : Type) [AddCommGroup V] [Module ℂ V] : Submodule ℂ (ℝ → V) :=
  Submodule.span ℂ {u | ∃ f : ℝ → ℂ, exponentialTail f ∧ ∃ v : V, u = fun t => f t • v}

theorem decaying_column {f : ℝ → ℂ} (h : exponentialTail f) (v : V) :
    (fun t => f t • v) ∈ decayingSpan V :=
  Submodule.subset_span ⟨f,h,v,rfl⟩

theorem decaying_map {f : ℝ → U} (h : f ∈ decayingSpan U) (L : U →ₗ[ℂ] V) :
    (fun t => L (f t)) ∈ decayingSpan V := by
  unfold decayingSpan at h
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,ha,x,rfl⟩ := h
    simp only [map_smul]
    exact decaying_column ha _
  | zero =>
    simp only [Pi.zero_apply, map_zero, smul_zero]
    exact (decayingSpan V).zero_mem
  | add _ _ _ _ h₁ h₂ =>
    simp only [Pi.add_apply,map_add]
    exact (decayingSpan V).add_mem h₁ h₂
  | smul c _ _ h =>
    simp only [Pi.smul_apply,map_smul]
    exact (decayingSpan V).smul_mem c h

theorem decaying_radius {f : ℝ → V} (h : f ∈ decayingSpan V) :
    (fun t => radiusC t • f t) ∈ decayingSpan V := by
  unfold decayingSpan at h
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,ha,x,rfl⟩ := h
    simp only [smul_smul]
    exact decaying_column (radius_tail ha) _
  | zero =>
    simp only [Pi.zero_apply, map_zero, smul_zero]
    exact (decayingSpan V).zero_mem
  | add _ _ _ _ h₁ h₂ =>
    simp only [Pi.add_apply,smul_add]
    exact (decayingSpan V).add_mem h₁ h₂
  | smul c _ _ h =>
    simp only [Pi.smul_apply,smul_comm (radiusC _) c]
    exact (decayingSpan V).smul_mem c h

theorem decaying_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℝ → E} (h : f ∈ decayingSpan E) : Tendsto f atTop (𝓝 0) := by
  unfold decayingSpan at h
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,ha,x,rfl⟩ := h
    simpa only [zero_smul] using (tail_limit ha).smul_const x
  | zero => exact tendsto_const_nhds
  | add _ _ _ _ h₁ h₂ => simpa only [zero_add] using h₁.add h₂
  | smul c _ _ h => simpa only [smul_zero] using h.const_smul c

#print axioms XuGap.NativeSchwartz.exponentialTail
#print axioms XuGap.NativeSchwartz.tail_limit
#print axioms XuGap.NativeSchwartz.radius_tail
#print axioms XuGap.NativeSchwartz.decayingSpan
#print axioms XuGap.NativeSchwartz.decaying_column
#print axioms XuGap.NativeSchwartz.decaying_map
#print axioms XuGap.NativeSchwartz.decaying_radius
#print axioms XuGap.NativeSchwartz.decaying_zero
end XuGap.NativeSchwartz
