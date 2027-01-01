import ActualOldStationaryPhysicalCurvatureValuePrice432

/-! Literal measured stationary original based-curvature
coefficient common positive envelope, BEFORE chart choice,
with actual complete color contraction. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
noncomputable section
variable {N:ℕ+}{k:ℕ}
variable (inc:ActualStationaryAxisIncidence N)
variable (B:ActualStationaryGraphTensor N k)
variable {i j:SpinSite N}(p:ActualStationaryGraphDegreeKey N k inc i j)

def actualOldStationaryDegreeMeasuredPrice432(c:Fin 3):ℝ:=
  ∑colors:Fin k→Fin 3,∑e:Fin 3,‖B i j p.endpoint p.arg colors c e‖

theorem actualOldStationaryDegreeMeasuredPrice_nonneg432(c:Fin 3):
    0≤actualOldStationaryDegreeMeasuredPrice432 inc B p c:=by
  unfold actualOldStationaryDegreeMeasuredPrice432
  positivity

theorem actualOldStationaryBasedColorProductNorm432
    (U:Paper.GaugeField N)(colors:Fin k→Fin 3)
    (hs:∀q:Fin k,|(actualStationarySelectedHit inc p q).sign|≤1):
    ‖∏q:Fin k,actualStationaryBasedValue U i.1
      (actualStationarySelectedHit inc p q) (colors q)‖≤1:=by
  rw [norm_prod]
  have h:=Finset.prod_le_prod (fun q _=>norm_nonneg _)
    (fun q _=>actualOldStationaryBasedValueBound432 U i.1 (actualStationarySelectedHit inc p q)
      (colors q) (hs q))
  simpa using h

theorem actualOldStationaryPeriodicDegreeMeasuredPrice_bound432
    (U:Paper.GaugeField N)(c d:Fin 3)
    (hs:∀q:Fin k,|(actualStationarySelectedHit inc p q).sign|≤1):
    ‖actualStationaryPeriodicDegreeCoeff inc U B p c d‖≤
      actualOldStationaryDegreeMeasuredPrice432 inc B p c:=by
  unfold actualStationaryPeriodicDegreeCoeff actualOldStationaryDegreeMeasuredPrice432
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _≤∑e:Fin 3,∑colors:Fin k→Fin 3,‖B i j p.endpoint p.arg colors c e‖:=by
      apply Finset.sum_le_sum
      intro e _
      rw [norm_mul]
      apply (mul_le_of_le_one_right (norm_nonneg _)
        (actualOldHistoryPaperTransportEntryNorm432 U i.1 p.endpoint e d)).trans
      simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro colors _
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (actualOldStationaryBasedColorProductNorm432 inc p U colors hs)
    _=_:=Finset.sum_comm

/-- Direct label-compatible majorant on the literal original
record including its true complete based hit lengths. -/
theorem actualOldStationaryDegreeMeasuredWeightedPrice432
    {Read:Type}(Key:SpinSite N→SpinSite N→Type)
    (decode:∀i j,Key i j→ActualStationaryGraphDegreeKey N k inc i j)
    (U:Paper.GaugeField N)(readMap:ActualStationaryLink N→List Read)(stride:ℕ)(a:ℝ)
    (i j:SpinSite N)(p:Key i j)(c d:Fin 3)
    (hs:∀q:Fin k,|(actualStationarySelectedHit inc (decode i j p) q).sign|≤1):
    let A:=actualStationaryPeriodicDegreeBank inc Key decode U B readMap stride a
    ‖A.coeff i j p c d‖*A.weight i j p≤
      actualOldStationaryDegreeMeasuredPrice432 inc B (decode i j p) c*
        Real.exp(a*stride*(actualStationaryGraphDegreeLength inc (decode i j p))) :=by
  intro A
  exact mul_le_mul_of_nonneg_right
    (actualOldStationaryPeriodicDegreeMeasuredPrice_bound432 inc B (decode i j p) U c d hs)
    (Real.exp_pos _).le

end
end Step17Source.Occupied.Marked
