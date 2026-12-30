import SeaLocal.Integral

/-! A single Borel test attains each of the two worst-case costs. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaLocal

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
variable (r : FixedRegulator) (j k : Slot r.geometry.n)
variable {x t y : ℝ} (ht : 0 < t) (hu : t ≤ 1)

include ht hu in
theorem weight_test {q : Spectator (bare r)} {L : ℝ} (x : ℝ)
    (bq : ∀ z, ‖q z‖ ≤ L * weight t z.2) :
    ‖response r j k x q‖ ≤ L * fullWeight r j k x t := by
  rw [response,fullWeight,← integral_const_mul]
  apply norm_integral_le_of_norm_le ((weight_integrable r j k ht hu x).const_mul L)
  apply Eventually.of_forall
  intro U
  rw [read,weightedTV,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro c _
  rw [norm_mul,← mul_assoc L]
  exact mul_le_mul_of_nonneg_right (bq (U,c)) (norm_nonneg _)

theorem test_change (x t : ℝ) {q : Spectator (bare r)} (hq : Measurable q)
    (bq : ∀ z, ‖q z‖ ≤ 1) :
    ‖response r j k t q - response r j k x q‖ ≤ fullChange r j k x t := by
  have e := read_integrable r j k hq bq
  rw [response,response,← integral_sub (e t) (e x),fullChange]
  apply norm_integral_le_of_norm_le (difference_integrable r j k x t)
  apply Eventually.of_forall
  intro U
  rw [read,read,← Finset.sum_sub_distrib,differenceTV]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro c _
  rw [← mul_sub,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (bq (U,c))

theorem optimal_change (x t : ℝ) :
    IsGreatest {d : ℝ | ∃ q : Spectator (bare r), Measurable q ∧ (∀ z, ‖q z‖ ≤ 1) ∧
      d = ‖response r j k t q - response r j k x q‖} (fullChange r j k x t) := by
  refine ⟨⟨_,(select_ok r j k x t).1,fun z => ((select_ok r j k x t).2 z).le,?_⟩,?_⟩
  · rw [change_read,Complex.norm_real,Real.norm_of_nonneg (fullChange_nn _ _ _ _ _)]
  · rintro _ ⟨q,hq,bq,rfl⟩
    exact test_change r j k x t hq bq

include ht hu in
theorem optimal_weight (x : ℝ) :
    IsGreatest {d : ℝ | ∃ q : Spectator (bare r), Measurable q ∧ (∀ z, ‖q z‖ ≤ weight t z.2) ∧
      d = ‖response r j k x q‖} (fullWeight r j k x t) := by
  refine ⟨⟨_,(saturate_ok r j k x t).1,fun z => ((saturate_ok r j k x t).2 z).le,?_⟩,?_⟩
  · rw [weight_read,Complex.norm_real,Real.norm_of_nonneg (fullWeight_nn _ _ _ _ _)]
  · rintro _ ⟨q,_,bq,rfl⟩
    simpa only [one_mul] using weight_test r j k ht hu (q:=q) (L:=1) x (by simpa using bq)

#print axioms XuGap.SeaLocal.weight_test
#print axioms XuGap.SeaLocal.test_change
#print axioms XuGap.SeaLocal.optimal_change
#print axioms XuGap.SeaLocal.optimal_weight

end XuGap.SeaLocal
