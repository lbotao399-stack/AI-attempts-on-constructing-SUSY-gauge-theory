import SchwartzGramContinuity
import ActualWordFlow

/-!
# Actual translated test and scalar Gram continuity

A fixed Schwartz profile is translated continuously in the full Schwartz
space topology. Weighted mean value on a unit ball uses one more derivative
of the original profile; the finite Schwartz seminorm bound is uniform in
the centre of the ball. This discharges the prior scalar Gram continuity
inputs for the actual normal and tangential word shifts.
-/
open Filter
open scoped SchwartzMap Topology ContDiff NNReal
namespace Step18.Canonical
noncomputable section

private def translationBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r n : ℕ) (f : 𝓢(E,ℂ)) : ℝ :=
  2 ^ r * ((Finset.Iic (r,n+1)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2)) f

private theorem translationBound_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r n : ℕ) (f : 𝓢(E,ℂ)) : 0 ≤ translationBound r n f := by
  unfold translationBound
  positivity

/-- The mean-value estimate for every point, with the weight taken at the
original (unshifted) point. All constants depend on the fixed profile and
seminorm orders, never on the position. -/
private theorem translation_weighted_difference {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (r n : ℕ) (f : 𝓢(E,ℂ))
    (a x : E) (ha : ‖a‖ ≤ 1) :
    ‖x‖^r * ‖iteratedFDeriv ℝ n f (x-a) - iteratedFDeriv ℝ n f x‖ ≤
      translationBound r n f * ‖a‖ := by
  have hd : Differentiable ℝ (iteratedFDeriv ℝ n f) :=
    (f.smooth ⊤).differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top n)
  let A := ‖x‖ ^ r
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hb (y : E) (hy : y ∈ Metric.closedBall x 1) :
      ‖fderiv ℝ (A • iteratedFDeriv ℝ n f) y‖ ≤ translationBound r n f := by
    rw [fderiv_const_smul (hd y)]
    have hxy : ‖y-x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    have hx : ‖x‖ ≤ 1 + ‖y‖ := by
      have h := norm_le_norm_add_norm_sub y x
      linarith
    calc
      _ ≤ ‖A‖ * ‖fderiv ℝ (iteratedFDeriv ℝ n f) y‖ := ContinuousLinearMap.opNorm_smul_le _ _
      _ = A * ‖iteratedFDeriv ℝ (n+1) f y‖ := by rw [Real.norm_of_nonneg hA, norm_fderiv_iteratedFDeriv]
      _ ≤ (1+‖y‖)^r * ‖iteratedFDeriv ℝ (n+1) f y‖ := by
        dsimp [A]; gcongr
      _ ≤ translationBound r n f :=
        SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (r,n+1)) le_rfl le_rfl f y
  have hxmem : x ∈ Metric.closedBall x 1 := Metric.mem_closedBall_self (by norm_num)
  have hax : x-a ∈ Metric.closedBall x 1 := by
    simp [Metric.mem_closedBall, ha]
  have hh := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => (hd y).const_smul A) hb (convex_closedBall x 1) hxmem hax
  change ‖A • iteratedFDeriv ℝ n f (x-a) - A • iteratedFDeriv ℝ n f x‖ ≤ _ at hh
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hA] at hh
  simpa [A, sub_sub_cancel_left] using hh

/-- Local Lipschitz estimate in each Schwartz seminorm. -/
theorem compSubConst_seminorm_difference {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (r n : ℕ) (f : 𝓢(E,ℂ))
    (a : E) (ha : ‖a‖ ≤ 1) :
    SchwartzMap.seminorm ℂ r n (SchwartzMap.compSubConstCLM ℂ a f - f) ≤
      translationBound r n f * ‖a‖ := by
  apply SchwartzMap.seminorm_le_bound
  · exact mul_nonneg (translationBound_nonneg r n f) (norm_nonneg _)
  · intro x
    change ‖x‖^r * ‖iteratedFDeriv ℝ n ((fun z => f (z-a)) - (f : E → ℂ)) x‖ ≤ _
    have hf' : ContDiff ℝ (n : ℕ∞) (fun z : E => f (z-a)) := (SchwartzMap.compSubConstCLM ℂ a f).smooth n
    rw [iteratedFDeriv_sub hf' (f.smooth n), Pi.sub_apply, iteratedFDeriv_comp_sub]
    exact translation_weighted_difference r n f a x ha

/-- Genuine translation continuity at zero in the Schwartz topology. -/
theorem compSubConst_tendsto_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : 𝓢(E,ℂ)) :
    Tendsto (fun a : E => SchwartzMap.compSubConstCLM ℂ a f) (𝓝 0) (𝓝 f) := by
  apply ((schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ _).mpr
  rintro ⟨r,n⟩ ε hε
  have hnorm : Tendsto (fun a : E => ‖a‖) (𝓝 0) (𝓝 0) := by simpa using continuous_norm.tendsto (0:E)
  have hb : Tendsto (fun a : E => translationBound r n f * ‖a‖) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := translationBound r n f)).mul hnorm
  filter_upwards [hnorm.eventually_lt_const (by norm_num : (0:ℝ)<1), hb.eventually_lt_const hε] with a ha he
  exact (compSubConst_seminorm_difference r n f a ha.le).trans_lt he

/-- Continuity of parameterized translation at every displacement. -/
theorem compSubConst_continuous {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : 𝓢(E,ℂ)) :
    Continuous (fun a : E => SchwartzMap.compSubConstCLM ℂ a f) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  have hz : Tendsto (fun b : E => b-a) (𝓝 a) (𝓝 0) := by
    have hc : Continuous (fun b : E => b-a) := continuous_id.sub continuous_const
    simpa using hc.tendsto a
  have h := (compSubConst_tendsto_zero (SchwartzMap.compSubConstCLM ℂ a f)).comp hz
  change Tendsto _ _ _
  simpa [Function.comp_def, SchwartzMap.compSubConstCLM_comp, sub_add_cancel] using h

/-- A common physical displacement moves all insertions, with no separation
or product assumption on the joint Schwartz profile. -/
theorem translateTest_continuous {k : ℕ} (f : JointTest k) :
    Continuous (fun v : Paper.Space => translateTest v f) :=
  (compSubConst_continuous f).comp (continuous_pi fun _ : Fin k => continuous_id)

/-- Fixed labels and lengths give a continuous source Gram as the second joint
test is translated, in real four-space. -/
theorem sourceGram_translate_continuous (S : Hierarchy) (R : LabelReflection)
    (axis : Fin 4) (u : ℝ) (w v : Word) :
    Continuous (fun z : Paper.Space => sourceGram S actualJointTensor R axis u w (v.translate z)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact sourceGram_tendsto S R axis u w.labels v.labels tendsto_const_nhds
    ((translateTest_continuous v.test).tendsto z)

#print axioms compSubConst_seminorm_difference
#print axioms compSubConst_tendsto_zero
#print axioms compSubConst_continuous
#print axioms translateTest_continuous
#print axioms sourceGram_translate_continuous
end
end Step18.Canonical

namespace Step19Prep.Actual
open Step18.Canonical
open scoped NNReal Topology
noncomputable section

theorem timeVector_continuous (axis : Fin 4) : Continuous (timeVector axis) := by
  unfold timeVector normalShift
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
  apply continuous_pi
  intro i
  exact Continuous.if_const (i = axis) (NNReal.continuous_coe.sub continuous_const) continuous_const

/-- Actual scalar time continuity, no supplied translation regularity field. -/
theorem source_time_continuous (S : Hierarchy) (R : LabelReflection)
    (axis : Fin 4) (u : ℝ) (w v : HalfWord axis u) :
    Continuous (fun t => halfGram S actualJointTensor R axis u w (timeShift t v)) :=
  (sourceGram_translate_continuous S R axis u w.val v.val).comp (timeVector_continuous axis)

/-- Actual scalar transverse continuity, no supplied regularity field. -/
theorem source_space_continuous (S : Hierarchy) (R : LabelReflection)
    (axis : Fin 4) (u : ℝ) (w v : HalfWord axis u) :
    Continuous (fun z => halfGram S actualJointTensor R axis u w (spaceShift z v)) :=
  (sourceGram_translate_continuous S R axis u w.val v.val).comp continuous_subtype_val

/-- Only source symmetries and the diagonal correlation bound remain as input;
parameter continuity is a theorem of the actual canonical Schwartz hierarchy. -/
theorem correlationInputOfBound (S : Hierarchy) (R : LabelReflection) (axis : Fin 4) (u : ℝ)
    (htime : ∀ s t x y, halfGram S actualJointTensor R axis u (timeShift s x) (timeShift t y) =
      halfGram S actualJointTensor R axis u x (timeShift (s+t) y))
    (hspace : ∀ z x y, halfGram S actualJointTensor R axis u (spaceShift z x) (spaceShift z y) =
      halfGram S actualJointTensor R axis u x y)
    (hbound : ∀ w, ∃ B : ℝ, ∀ t, ‖halfGram S actualJointTensor R axis u w (timeShift t w)‖ ≤ B) :
    CorrelationInput axis u (halfGram S actualJointTensor R axis u) where
  time_balance := htime
  space_invariant := hspace
  diagonal_bound := hbound
  time_continuous := source_time_continuous S R axis u
  space_continuous := source_space_continuous S R axis u

#print axioms timeVector_continuous
#print axioms source_time_continuous
#print axioms source_space_continuous
#print axioms correlationInputOfBound
end
end Step19Prep.Actual
