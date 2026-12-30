import XuGap.ForwardSea
import XuGap.ForwardAppend

/-!
# Carrying the vacuum density through a chronological draw

When the weight depends only on the bare array, the same forward
conditional remains valid at a held complete prefix. No assertion
about a reverse conditional is involved.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
open XuGap.ActualFiniteSU2OverlapU01 (Site Link Config SU2 gaugeHaar)
open XuGap.ActualStationaryCompleteRawRead944
open XuGap.ActualStationaryCompleteRawBoundedRead944
open XuGap.OriginalCompleteRawJointMeasure851
namespace XuGap.Forward

variable {Ω V : Type} [MeasurableSpace Ω] [MeasurableSpace V]

theorem past_density (μ : Measure Ω) (ν : Measure V) [SFinite ν]
    {a : Ω → ℝ≥0∞} {b : Ω × V → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b) :
    ((μ.prod ν).withDensity b).withDensity (fun z => a z.1) =
    ((μ.withDensity a).prod ν).withDensity b := by
  have h : Measurable (fun z : Ω × V => a z.1) := ha.comp measurable_fst
  rw [prod_withDensity_left ha,← withDensity_mul _ hb h,← withDensity_mul _ h hb,mul_comm]

variable (r : XuGap.ActualU1FiniteRegulator)

theorem sea_draw (H : Law r.geometry.n Ω) (mass : ℝ) (ν : Measure V)
    [IsProbabilityMeasure ν] :
    sea r (H.draw ν) mass = (sea r H mass).prod ν :=
  (prod_withDensity_left (vacuum_measurable r H mass)).symm

variable {n m : ℕ} {S O : Type} [MeasurableSpace S] {A B T K : Type}
    [Fintype A] [Fintype B] [Fintype T] [Fintype K] {y : ℝ}
    [MeasurableSpace (OriginalWholeTag944 m A B T)]
    [MeasurableSingletonClass (OriginalWholeTag944 m A B T)]
    (D : CompleteRawStep (n := n) (m := m) (A := A) (B := B) (T := T) (K := K) S O y)

variable (H : Law r.geometry.n S) (mass : ℝ) (P : Policy D)

theorem sea_raw :
    sea r (H.raw D P) mass =
      ((sea r H mass).prod (wholeSampleMeasure m A B T K)).withDensity (wholeJointDensity D) := by
  haveI : SFinite (wholeSampleMeasure m A B T K) := by
    unfold wholeSampleMeasure
    infer_instance
  let ν := wholeSampleMeasure m A B T K
  let b := wholeJointDensity D
  let a := vacuumDensity r H mass
  change ((H.μ.prod ν).withDensity b).withDensity (fun z => a z.1) =
    ((H.μ.withDensity a).prod ν).withDensity b
  exact past_density H.μ ν (a := a) (b := b) (vacuum_measurable r H mass) P.joint_measurable

theorem sea_prefix :
    (sea r (H.raw D P) mass).map Prod.fst = sea r H mass := by
  rw [sea_raw]
  exact actual_whole_raw_marginal D P.noise (sea r H mass) P.weight_positive P.joint_measurable

#print axioms XuGap.Forward.past_density
#print axioms XuGap.Forward.sea_draw
#print axioms XuGap.Forward.sea_raw
#print axioms XuGap.Forward.sea_prefix

end XuGap.Forward
