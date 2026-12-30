import XuGap.ForwardGood
import XuGap.ForwardRawSuffix

/-!
# Comparing the original predictive step after forgetting part of the history
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
open XuGap.ActualFiniteSU2OverlapU01 (Site Link Config SU2 gaugeHaar)
open XuGap.ActualStationaryCompleteRawRead944
open XuGap.ActualStationaryCompleteRawBoundedRead944
open XuGap.OriginalCompleteRawJointMeasure851
namespace XuGap.Forward

variable {n m : ℕ} {S O : Type} [MeasurableSpace S] {A B T K : Type}
    [Fintype A] [Fintype B] [Fintype T] [Fintype K] {y : ℝ}
    [MeasurableSpace (OriginalWholeTag944 m A B T)]
    [MeasurableSingletonClass (OriginalWholeTag944 m A B T)]
    {D : CompleteRawStep (n := n) (m := m) (A := A) (B := B) (T := T) (K := K) S O y}
    (P : Policy D)
include P

theorem Policy.at_prefix (s : S) :
    rawStep D (Measure.dirac s) = (conditional D s).map (Prod.mk s) := by
  haveI : SFinite (wholeSampleMeasure m A B T K) := by
    unfold wholeSampleMeasure
    infer_instance
  rw [rawStep,densityStep,Measure.dirac_prod]
  exact (map_density _ (measurable_const.prodMk measurable_id) P.joint_measurable).symm

variable {X O' : Type} [MeasurableSpace X]
    {D' : CompleteRawStep (n := n) (m := m) (A := A) (B := B) (T := T) (K := K) X O' y}
    (P' : Policy D') {p : S → X} (hp : Measurable p)
include P' hp

theorem Policy.point_agree (s : S) (h : conditional D s = conditional D' (p s)) :
    (rawStep D (Measure.dirac s)).map (Prod.map p id) = rawStep D' (Measure.dirac (p s)) := by
  have hq : Measurable (Prod.map p (id : WholeSample m A B T K → _)) :=
    (hp.comp measurable_fst).prodMk measurable_snd
  have hs : Measurable (Prod.mk s : WholeSample m A B T K → _) :=
    measurable_const.prodMk measurable_id
  rw [P.at_prefix,P'.at_prefix,h,Measure.map_map hq hs]
  rfl

theorem Policy.forget {E : Set X} (he : MeasurableSet E)
    (h : ∀ s, p s ∉ E → conditional D s = conditional D' (p s))
    {μ ν : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ε : ℝ}
    (hd : DualBound (μ.map p) (ν.map p) ε) :
    DualBound ((rawStep D μ).map (Prod.map p id)) ((rawStep D ν).map (Prod.map p id))
      ((μ.map p).real E + ε + (ν.map p).real E) := by
  have hq : Measurable (Prod.map p (id : WholeSample m A B T K → _)) :=
    (hp.comp measurable_fst).prodMk measurable_snd
  exact (P.suffix.follow (suffix_map hq)).off_flag P'.suffix hp he
    (fun s hs => P.point_agree P' hp s (h s hs)) hd

#print axioms XuGap.Forward.Policy.at_prefix
#print axioms XuGap.Forward.Policy.point_agree
#print axioms XuGap.Forward.Policy.forget

end XuGap.Forward
