import XuGap.SmoothedColumn
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The fixed frequency window on the short-smear column, Xu D.3

The unit-to-unit block is unchanged. Only three output intervals
survive the outer test. Its bound therefore uses the polynomial
point constant, with no seminorm of the preliminary regularization.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [AddCommGroup D] [Module ℂ D] {E : EnergyPieces D H}
  {m : ℕ} {C : ℝ} {T : TimeField E m C}

def TimeField.OutputBand (T : TimeField E m C) (P : H →L[ℂ] H) : Prop :=
  ∀ j t, P * T.block j 0 t = if j = 0 then T.block 0 0 t else 0

def windowCost (m : ℕ) (C : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 3, (∫ t, ‖timeLow t‖) * (C * (1+(j:ℝ))^m)

theorem windowCost_nonneg (m : ℕ) {C : ℝ} (h : 0 ≤ C) : 0 ≤ windowCost m C :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (integral_nonneg (fun _ => norm_nonneg _))
    (by positivity))

variable [CompleteSpace H]

theorem TimeField.low_fixed (h : T.Spectral) :
    timeBlock T timeLow 0 0 = T.block 0 0 0 := by
  let g (j : ℕ) := timeDilate timeLow (2^j)
  have hm (j : ℕ) : (∫ t, g j t) = 1 :=
    (timeDilate_mass timeLow (by positivity)).trans timeLow_mass
  have hi (f : TimeTest) : Integrable (fun t => f t • T.block 0 0 t) :=
    smear_integrable volume _ (T.cont 0 0) (T.point 0 0)
  have he (j : ℕ) : timeBlock T timeLow 0 0 = timeBlock T (g j) 0 0 := by
    have hv := TimeField.spectral_zero h (timeLow - g j) 0 0 (by
      intro x hx y hy
      simp only [Nat.cast_zero,zero_add] at hx hy
      have hz : |x-y| ≤ 1 := abs_sub_le_iff.mpr
        ⟨by linarith [hx.2,hy.1],by linarith [hy.2,hx.1]⟩
      have hk : |(x-y)/(2:ℝ)^j| ≤ 1 := by
        rw [abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^j)]
        exact (div_le_one (by positivity)).mpr (hz.trans (one_le_pow₀ (by norm_num)))
      unfold g
      rw [timeFreq_sub,timeDilate_freq timeLow (by positivity),timeLow_freq,
        timeLow_freq,timeCut_one hk,timeCut_one hz,sub_self])
    simp only [SchwartzMap.sub_apply, sub_smul] at hv
    rw [integral_sub (hi _) (hi _)] at hv
    exact sub_eq_zero.mp hv
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  have ht := (dyadic_moment timeLow).const_mul (2*C)
  rw [mul_zero] at ht
  apply ge_of_tendsto ht
  refine Eventually.of_forall (fun j => ?_)
  rw [he j]
  refine timeMoment_error _ (hm j) (hi _) _ _ (fun t => ?_)
  simpa using T.shift_bound 0 0 0 t

theorem TimeField.high_killed (h : T.Spectral) (j : ℕ) (hj : 3 ≤ j) :
    timeBlock T timeLow j 0 = 0 := by
  apply TimeField.spectral_zero h
  intro x hx y hy
  have he : (3:ℝ) ≤ j := by exact_mod_cast hj
  have hp : 2 ≤ |x-y| := by
    have ha := hy.2
    simp only [Nat.cast_zero] at ha
    exact (show 2 ≤ x-y by linarith [hx.1]).trans (le_abs_self _)
  rw [timeLow_freq,timeCut_zero hp,Complex.ofReal_zero]

def TimeField.lowWindow (T : TimeField E m C) : H →L[ℂ] H :=
  ∑ j ∈ Finset.range 3, timeBlock T timeLow j 0

omit [CompleteSpace H] in
theorem TimeField.window_bound (T : TimeField E m C) :
    ‖T.lowWindow‖ ≤ windowCost m C := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  apply convolution_L1 volume timeLow timeLow.integrable
  intro t
  simpa using T.point j 0 t

theorem TimeField.window_unit (h : T.Spectral) {P : H →L[ℂ] H} (hp : T.OutputBand P) :
    P * T.lowWindow = T.block 0 0 0 := by
  rw [TimeField.lowWindow, Finset.mul_sum]
  have hu (j : ℕ) : P * timeBlock T timeLow j 0 =
      if j = 0 then timeBlock T timeLow 0 0 else 0 := by
    let L := ContinuousLinearMap.mul ℂ (H →L[ℂ] H) P
    have hi := smear_integrable volume timeLow (T.cont j 0) (T.point j 0)
    change L (∫ t, timeLow t • T.block j 0 t) = _
    rw [← L.integral_comp_comm hi]
    simp only [map_smul]
    change (∫ t, timeLow t • (P * T.block j 0 t)) = _
    simp_rw [hp j]
    by_cases hz : j = 0 <;> simp [hz,timeBlock]
  simp_rw [hu]
  simp [TimeField.low_fixed h]

theorem UniformOrbit.integral {ι G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (T : UniformOrbit ι G) (i : ι) (g : TimeTest) :
    (∫ t, g t • T.full i t) = ∑' j, ∫ t, g t • T.block i j t := by
  symm
  apply HasSum.tsum_eq
  apply hasSum_integral_of_dominated_convergence (fun j t => ‖g t‖ * T.cost j)
  · intro j
    have hc : Continuous (T.block i j) := continuous_iff_continuousAt.mpr
      (fun t => (T.motion i j t).continuousAt)
    exact (g.continuous.smul hc).aestronglyMeasurable
  · intro j
    filter_upwards with t
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (T.point i j t) (norm_nonneg _)
  · exact Eventually.of_forall fun t => T.sum_cost.mul_left _
  · simp_rw [tsum_mul_left]
    exact g.integrable.norm.mul_const _
  · filter_upwards with t
    have h : Summable (fun j => T.block i j t) :=
      Summable.of_norm_bounded _ T.sum_cost (fun j => T.point i j t)
    exact h.hasSum.const_smul (g t)

theorem short_window {ι : Type*} {R : ι → EnergyPieces D H}
    {A B : ∀ i, TimeField (R i) m C} {f : TimeTest}
    (h : ∀ i, TimeAverageOf (A i) (B i) f) (hc : 0 ≤ C)
    (hs : ∀ i, (A i).Spectral) {r δ : ℝ} (hr : 0 < r) (hd : 0 < δ) :
    ∃ c : ShortShift r →₀ ℂ, ∀ i,
      ‖(A i).lowWindow - shortSum c ((prepareOrbit h hc).full i)‖ < δ := by
  let T := prepareOrbit h hc
  obtain ⟨c,he⟩ := T.simultaneous hr hd timeLow.integrable
  refine ⟨c,fun i => ?_⟩
  specialize he i
  rw [T.integral i timeLow,tsum_eq_sum (s := Finset.range 3)] at he
  · exact he
  · intro j hj
    exact TimeField.high_killed (hs i) _ (le_of_not_gt (mt Finset.mem_range.mpr hj))

#print axioms XuGap.windowCost_nonneg
#print axioms XuGap.TimeField.low_fixed
#print axioms XuGap.TimeField.high_killed
#print axioms XuGap.TimeField.window_bound
#print axioms XuGap.TimeField.window_unit
#print axioms XuGap.UniformOrbit.integral
#print axioms XuGap.short_window

end XuGap
