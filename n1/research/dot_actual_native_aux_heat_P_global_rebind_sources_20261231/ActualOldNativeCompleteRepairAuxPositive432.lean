import XuGap.ActualStationaryCompleteRepairSigned944

/-! Actual positive auxiliary reference bound. The very same
(118.4) colour/instruction-cycle, mark, Haar frame and priority
law as completeRepairRead, not a new observer distribution.
Native source candidate; syntax/replay separate. -/
namespace XuGap.ActualStationaryCompleteRepairSigned944
open MeasureTheory
open scoped BigOperators
open XuGap.ActualRepairInstructionJoint948
open XuGap.ActualRepairInstructionCycleWeight948
open XuGap.ActualSU2HaarU01 (SU2 haar)
noncomputable section
variable {C Aux G X:Type*}[Fintype C][DecidableEq C]
  [Fintype Aux][DecidableEq Aux][Fintype G][Fintype X]

theorem actualColourWeightNonneg432 (len:C→ℕ)(q:Colours len):
    0≤colourWeight len q:=by
  unfold colourWeight
  exact Finset.prod_nonneg fun c _=>cycle_probability_nonnegative _ (q c)

theorem actualMarkWeightNonneg432 (m:Aux→G):
    0≤markWeight m:=by
  unfold markWeight markPointWeight
  exact Finset.prod_nonneg fun _ _=>inv_nonneg.mpr (Nat.cast_nonneg _)

/-- Genuine complete repair observer at one fixed held
outer argument. Positivity of each colour and mark weight
is proved from the actual deletion/instruction law. It is
not inferred from their sum being one. -/
theorem actualRepairAuxNormBound432 [Nonempty G]
    (len:C→ℕ)(hl:∀c,cycleTotal (len c)≠0)
    (F:AuxObserver (Aux:=Aux) (G:=G) (X:=X) len)
    (hF:AuxIntegrable len F)(R:ℝ)(hR:0≤R)
    (hB:∀c m g p,‖F c m g p‖≤R):
    ‖repairAuxRead len F‖≤R:=by
  classical
  have hp:∀c m g,
      ‖∫ p:X→ℝ,F c m g p ∂(Measure.pi fun _ :X=>priorities)‖≤R:=by
    intro c m g
    calc
      _≤∫ p:X→ℝ,‖F c m g p‖ ∂(Measure.pi fun _ :X=>priorities):=
        norm_integral_le_integral_norm _
      _≤∫ _p:X→ℝ,R ∂(Measure.pi fun _ :X=>priorities):=
        integral_mono_ae (hF.1 c m g).norm (integrable_const R)
          (Filter.Eventually.of_forall (hB c m g))
      _=R:=by simp [integral_const,measureReal_univ_eq_one]
  have hg:∀c m,
      ‖∫ g:X→SU2,∫ p:X→ℝ,F c m g p
        ∂(Measure.pi fun _ :X=>priorities)
        ∂(Measure.pi fun _ :X=>haar)‖≤R:=by
    intro c m
    calc
      _≤∫ g:X→SU2,‖∫ p:X→ℝ,F c m g p
          ∂(Measure.pi fun _ :X=>priorities)‖
          ∂(Measure.pi fun _ :X=>haar):=norm_integral_le_integral_norm _
      _≤∫ _g:X→SU2,R ∂(Measure.pi fun _ :X=>haar):=
        integral_mono_ae (hF.2 c m).norm (integrable_const R)
          (Filter.Eventually.of_forall (hp c m))
      _=R:=by simp [integral_const,measureReal_univ_eq_one]
  unfold repairAuxRead
  calc
    _≤∑q:Colours len,∑m:Aux→G,
      ‖(∫ g:X→SU2,∫ p:X→ℝ,F q m g p
         ∂(Measure.pi fun _ :X=>priorities)
         ∂(Measure.pi fun _ :X=>haar))*(colourWeight len q:ℂ)*(markWeight m:ℂ)‖:=by
      refine (norm_sum_le _ _).trans ?_
      exact Finset.sum_le_sum fun q _=>norm_sum_le _ _
    _≤∑q:Colours len,∑m:Aux→G,R*colourWeight len q*markWeight m:=by
      apply Finset.sum_le_sum
      intro q _
      apply Finset.sum_le_sum
      intro m _
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (actualColourWeightNonneg432 len q),
        abs_of_nonneg (actualMarkWeightNonneg432 m)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hg q m) (actualColourWeightNonneg432 len q))
        (actualMarkWeightNonneg432 m)
    _=R:=by
      simp_rw [←Finset.mul_sum,mark_weight_unit, mul_one]
      rw [←Finset.mul_sum,colour_weight_unit len hl,mul_one]

end
end XuGap.ActualStationaryCompleteRepairSigned944
