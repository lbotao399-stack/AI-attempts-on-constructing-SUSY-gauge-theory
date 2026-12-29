import XuGap.ActualCenterContinuousMeasure
import XuGap.ActualCenterRealLpApprox
import XuGap.ActualCenterRegularAdd
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported ENNReal
namespace XuGap
variable {H X:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
 (T:C(X,ℂ)→⋆ₐ[ℂ](H→L[ℂ]H)) (w:ℕ→H)
def actualCenterPrefixMeasure : ℕ→Measure X
  | 0=>actualCenterScalarMeasure T (w 0)
  | (n+1)=>actualCenterPrefixMeasure n + actualCenterScalarMeasure T (w (n+1))
theorem actualCenterPrefixMeasure_finite (n:ℕ):IsFiniteMeasure (actualCenterPrefixMeasure T w n):=by
  induction n with
  | zero=>
    dsimp only [actualCenterPrefixMeasure]
    letI:(actualCenterScalarMeasure T (w 0)).Regular:=by
      dsimp [actualCenterScalarMeasure,RealRMK.rieszMeasure];infer_instance
    infer_instance
  | succ n ih=>
    letI:IsFiniteMeasure (actualCenterPrefixMeasure T w n):=ih
    letI:(actualCenterScalarMeasure T (w (n+1))).Regular:=by
      dsimp [actualCenterScalarMeasure,RealRMK.rieszMeasure];infer_instance
    letI:IsFiniteMeasure (actualCenterScalarMeasure T (w (n+1))):=inferInstance
    dsimp only [actualCenterPrefixMeasure];infer_instance
theorem actualCenterPrefixMeasure_regular (n:ℕ):(actualCenterPrefixMeasure T w n).Regular:=by
  induction n with
  | zero=>dsimp [actualCenterPrefixMeasure,actualCenterScalarMeasure,RealRMK.rieszMeasure];infer_instance
  | succ n ih=>
    letI: (actualCenterPrefixMeasure T w n).Regular:=ih
    letI:(actualCenterScalarMeasure T (w (n+1))).Regular:=by
      dsimp [actualCenterScalarMeasure,RealRMK.rieszMeasure];infer_instance
    letI:IsFiniteMeasure (actualCenterPrefixMeasure T w n):=actualCenterPrefixMeasure_finite T w n
    letI:IsFiniteMeasure (actualCenterScalarMeasure T (w (n+1))):=inferInstance
    dsimp only [actualCenterPrefixMeasure]
    exact actualCenterRegularAdd _ _
theorem actualCenterPrefixMeasure_le (n i:ℕ) (hi:i≤n):
    actualCenterScalarMeasure T (w i)≤actualCenterPrefixMeasure T w n:=by
  induction n with
  | zero=>have he:i=0:=Nat.eq_zero_of_le_zero hi;subst i;exact le_rfl
  | succ n ih=>
    by_cases h:i=n+1
    · subst i
      exact Measure.le_add_left le_rfl
    · exact (ih (by omega)).trans (Measure.le_add_right le_rfl)
theorem actualCenterCommonApprox (A:Set X) (hA:MeasurableSet A):
    ∃ f:ℕ→(C_c(X,ℝ)), (∀ n x,0≤f n x∧f n x≤1)∧
      ∀ i,Tendsto (fun n=>eLpNorm (fun x=>f n x-actualCenterIndicator A x) 2
        (actualCenterScalarMeasure T (w i))) atTop (𝓝 0):=by
  have h(n:ℕ):∃ f:C_c(X,ℝ),(∀ x,0≤f x∧f x≤1)∧
      eLpNorm (fun x=>f x-actualCenterIndicator A x) 2 (actualCenterPrefixMeasure T w n)≤ENNReal.ofReal (1/(1+(n:ℝ))) :=by
    letI:=actualCenterPrefixMeasure_regular T w n
    letI:=actualCenterPrefixMeasure_finite T w n
    exact actualCenterIndicator_approx (actualCenterPrefixMeasure T w n) A hA _ (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
  choose f hF hE using h
  refine ⟨f,hF,fun i=>?_⟩
  have hlim:Tendsto (fun n:ℕ=>ENNReal.ofReal (1/(1+(n:ℝ)))) atTop (𝓝 0):=by
    have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [Function.comp_def,ENNReal.ofReal_zero,add_comm] using ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall fun _=>bot_le
  · filter_upwards [eventually_ge_atTop i] with n hn
    exact (eLpNorm_mono_measure _ (actualCenterPrefixMeasure_le T w n i hn)).trans (hE n)
#print axioms XuGap.actualCenterPrefixMeasure_regular
#print axioms XuGap.actualCenterPrefixMeasure_finite
#print axioms XuGap.actualCenterPrefixMeasure_le
#print axioms XuGap.actualCenterCommonApprox
end XuGap
