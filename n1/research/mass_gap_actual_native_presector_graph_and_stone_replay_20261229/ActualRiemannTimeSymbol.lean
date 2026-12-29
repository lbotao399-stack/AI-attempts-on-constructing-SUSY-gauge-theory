import XuGap.ActualFiniteTimeSymbol
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
open Filter Topology MeasureTheory Set
namespace XuGap
theorem actualTimePhase_sub_bound (E x y:ℝ):
    ‖timePhase E x-timePhase E y‖≤2 * |E| * |x-y|:=by
  have hPhase:timePhase E x=timePhase E y*timePhase E (x-y):=by
    unfold timePhase
    rw [←Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hPhase,show timePhase E y*timePhase E (x-y)-timePhase E y=
    timePhase E y*(timePhase E (x-y)-1) by ring,norm_mul,timePhase_norm,one_mul]
  by_cases h:(x-y)*E=0
  · simp [timePhase,h]
    positivity
  · have hs:=phaseSlope_le (x-y) E
    rw [phaseSlope,if_neg h,norm_div,Complex.norm_real,Real.norm_eq_abs,
      div_le_iff₀ (abs_pos.mpr h),abs_mul] at hs
    calc
      _≤2 * (|x-y| * |E|):=hs
      _=_:=by ring
def actualRiemannTime (n k:ℕ):ℝ:=
  -((n:ℝ)+1)+(k:ℝ)/((n:ℝ)+1)
def actualRiemannNumber (n:ℕ):ℕ:=2*(n+1)^2
def actualRiemannCoeff (f:TimeTest) (n k:ℕ):ℂ:=
  ∫ t in actualRiemannTime n k..actualRiemannTime n (k+1), f t
theorem actualRiemannTime_step (n k:ℕ):
    actualRiemannTime n (k+1)-actualRiemannTime n k=1/((n:ℝ)+1):=by
  unfold actualRiemannTime
  push_cast
  ring
theorem actualRiemannTime_mono (n k:ℕ):
    actualRiemannTime n k≤actualRiemannTime n (k+1):=by
  linarith [actualRiemannTime_step n k,show 0≤1/((n:ℝ)+1) by positivity]
theorem actualRiemannTime_first (n:ℕ):
    actualRiemannTime n 0=-((n:ℝ)+1):=by simp [actualRiemannTime]
theorem actualRiemannTime_last (n:ℕ):
    actualRiemannTime n (actualRiemannNumber n)=((n:ℝ)+1):=by
  unfold actualRiemannTime actualRiemannNumber
  push_cast
  field_simp; ring
theorem actualRiemannCoeff_L1 (f:TimeTest) (n:ℕ):
    ∑ k∈Finset.range (actualRiemannNumber n),‖actualRiemannCoeff f n k‖≤∫ t,‖f t‖:=by
  calc
    _≤∑ k∈Finset.range (actualRiemannNumber n),
        ∫ t in actualRiemannTime n k..actualRiemannTime n (k+1),‖f t‖:=
      Finset.sum_le_sum fun k _=>intervalIntegral.norm_integral_le_integral_norm
        (actualRiemannTime_mono n k)
    _=∫ t in -((n:ℝ)+1)..((n:ℝ)+1),‖f t‖:=by
      rw [intervalIntegral.sum_integral_adjacent_intervals
        (fun _ _=>f.continuous.norm.intervalIntegrable _ _),
        actualRiemannTime_first,actualRiemannTime_last]
    _≤_:=by
      rw [intervalIntegral.integral_of_le (by linarith : -((n:ℝ)+1)≤((n:ℝ)+1))]
      exact integral_mono_measure (Measure.restrict_le_self) (Eventually.of_forall fun _=>norm_nonneg _)
        (f.integrable.norm)
theorem actualRiemannSymbol_uniform (f:TimeTest) (n:ℕ) (p:FourMomentum):
    ‖actualFiniteTimeSymbol (actualRiemannNumber n) (actualRiemannCoeff f n)
      (actualRiemannTime n) p‖≤∫ t,‖f t‖:=by
  unfold actualFiniteTimeSymbol
  refine (norm_sum_le _ _).trans ?_
  simp only [axis_wave,component_zero,norm_mul,timePhase_norm,mul_one]
  exact actualRiemannCoeff_L1 f n
theorem actualRiemannSymbol_error (f:TimeTest) (n:ℕ) (p:FourMomentum):
    ‖actualFiniteTimeSymbol (actualRiemannNumber n) (actualRiemannCoeff f n)
      (actualRiemannTime n) p-
      ∫ t in -((n:ℝ)+1)..((n:ℝ)+1),f t*timePhase p.1 t‖≤
      (2 * |p.1|/((n:ℝ)+1))*(∫ t,‖f t‖):=by
  let g:=fun t:ℝ=>f t*timePhase p.1 t
  have hg:Continuous g:=f.continuous.mul (timePhase_cont _)
  have hInt:(∫ t in -((n:ℝ)+1)..((n:ℝ)+1),g t)=
      ∑ k∈Finset.range (actualRiemannNumber n),
        ∫ t in actualRiemannTime n k..actualRiemannTime n (k+1),g t:=by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun _ _=>hg.intervalIntegrable _ _),
      actualRiemannTime_first,actualRiemannTime_last]
  change ‖actualFiniteTimeSymbol _ _ _ p-(∫ t in -((n:ℝ)+1)..((n:ℝ)+1),g t)‖≤_
  rw [hInt]
  unfold actualFiniteTimeSymbol
  rw [←Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _≤∑ k∈Finset.range (actualRiemannNumber n),
         (2*|p.1|/((n:ℝ)+1))*
           (∫ t in actualRiemannTime n k..actualRiemannTime n (k+1),‖f t‖):=by
      apply Finset.sum_le_sum
      intro k hk
      let a:=actualRiemannTime n k
      let b:=actualRiemannTime n (k+1)
      have hab:a≤b:=actualRiemannTime_mono n k
      rw [axis_wave,component_zero,actualRiemannCoeff,←intervalIntegral.integral_mul_const,
        ←intervalIntegral.integral_sub
          ((f.continuous.mul continuous_const).intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
      refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
      rw [←intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on hab
        (((f.continuous.mul continuous_const).sub hg).norm.intervalIntegrable _ _)
        ((continuous_const.mul f.continuous.norm).intervalIntegrable _ _)
      intro x hx
      rw [←mul_sub,norm_mul]
      have hxy:|a-x|≤1/((n:ℝ)+1):=by
        rw [abs_of_nonpos (by linarith [hx.1])]
        have hs:=actualRiemannTime_step n k
        dsimp [a,b] at *
        linarith [hx.2]
      rw [mul_comm (2*|p.1|/((n:ℝ)+1))]
      refine mul_le_mul_of_nonneg_left ((actualTimePhase_sub_bound _ _ _).trans ?_) (norm_nonneg _)
      calc
        _≤2 * |p.1| * (1/((n:ℝ)+1)):=mul_le_mul_of_nonneg_left hxy (by positivity)
        _=_:=by ring
    _= (2*|p.1|/((n:ℝ)+1))*(∫ t in -((n:ℝ)+1)..((n:ℝ)+1),‖f t‖):=by
      rw [←Finset.mul_sum,intervalIntegral.sum_integral_adjacent_intervals
        (fun _ _=>f.continuous.norm.intervalIntegrable _ _),actualRiemannTime_first,actualRiemannTime_last]
    _≤_:=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [intervalIntegral.integral_of_le (by linarith : -((n:ℝ)+1)≤((n:ℝ)+1))]
      exact integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun _=>norm_nonneg _)
        f.integrable.norm
#print axioms XuGap.actualTimePhase_sub_bound
#print axioms XuGap.actualRiemannTime_step
#print axioms XuGap.actualRiemannTime_mono
#print axioms XuGap.actualRiemannTime_first
#print axioms XuGap.actualRiemannTime_last
#print axioms XuGap.actualRiemannCoeff_L1
#print axioms XuGap.actualRiemannSymbol_uniform
#print axioms XuGap.actualRiemannSymbol_error
end XuGap
