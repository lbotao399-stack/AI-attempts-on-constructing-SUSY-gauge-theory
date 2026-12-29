import XuGap.ActualCommonCentralProbability
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace XuGap
variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)

/-- The same original central projection gives the exact diagonal vector
measure for any actual word/graph vector. -/
def actualCommonCentralVectorMeasure (u:H):Measure Λ:=
  Measure.ofMeasurable (fun A _=>ENNReal.ofReal (‖p A u‖^2))
    (by simp [P.zero])
    (by
      intro f hf hd
      have h:=actualCommonCentralMass_hasSum p P f hf hd u
      change ENNReal.ofReal (‖p (⋃ n,f n) u‖^2)=∑' n,ENNReal.ofReal (‖p (f n) u‖^2)
      rw [←ENNReal.ofReal_tsum_of_nonneg (fun n=>sq_nonneg _) h.summable,h.tsum_eq])

theorem actualCommonCentralVectorMeasure_apply (u:H) (A:Set Λ) (hA:MeasurableSet A):
    actualCommonCentralVectorMeasure p P u A=ENNReal.ofReal (‖p A u‖^2):=by
  unfold actualCommonCentralVectorMeasure
  exact Measure.ofMeasurable_apply _ hA

theorem actualCommonCentralVectorMeasure_finite (u:H):IsFiniteMeasure (actualCommonCentralVectorMeasure p P u):=by
  constructor
  rw [actualCommonCentralVectorMeasure_apply _ _ _ _ MeasurableSet.univ,P.one]
  exact ENNReal.ofReal_lt_top

variable (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))

include hDense hGround hTrans in
theorem actualCommonCenterMeasure_null (A:Set Λ) (hA:MeasurableSet A):
    actualCommonCenterMeasure p P A=0 ↔ p A=0:=by
  rw [actualCommonCenterMeasure_apply _ _ _ hA,ENNReal.ofReal_eq_zero]
  have hnon:0≤actualCommonCentralWeight F (p A):=sq_nonneg _
  have he:actualCommonCentralWeight F (p A)≤0 ↔ actualCommonCentralWeight F (p A)=0:=
    ⟨fun h=>le_antisymm h hnon,fun h=>h.le⟩
  rw [he]
  exact actualCommonCentralWeight_null hDense hGround hTrans (p A) (P.graph A hA)

include hDense hGround hTrans in
theorem actualCommonCentralVectorMeasure_ac (u:H):
    actualCommonCentralVectorMeasure p P u ≪ actualCommonCenterMeasure p P:=by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA h0
  rw [actualCommonCentralVectorMeasure_apply _ _ _ _ hA,
    (actualCommonCenterMeasure_null p P hDense hGround hTrans A hA).mp h0]
  simp

include hDense hGround hTrans in
theorem actualCommonCentralVectorMeasure_rn (u:H):
    (actualCommonCenterMeasure p P).withDensity
       ((actualCommonCentralVectorMeasure p P u).rnDeriv (actualCommonCenterMeasure p P))=
    actualCommonCentralVectorMeasure p P u:=by
  letI:=actualCommonCentralVectorMeasure_finite p P u
  letI:=actualCommonCenterMeasure_probability p P
  exact Measure.withDensity_rnDeriv_eq _ _ (actualCommonCentralVectorMeasure_ac p P hDense hGround hTrans u)

#print axioms XuGap.actualCommonCentralVectorMeasure_apply
#print axioms XuGap.actualCommonCentralVectorMeasure_finite
#print axioms XuGap.actualCommonCenterMeasure_null
#print axioms XuGap.actualCommonCentralVectorMeasure_ac
#print axioms XuGap.actualCommonCentralVectorMeasure_rn
end XuGap
