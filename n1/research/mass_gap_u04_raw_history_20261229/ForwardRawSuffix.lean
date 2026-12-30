import XuGap.ForwardProject

/-!
# When the actual predictive law factors through the recorded state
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
    (D : CompleteRawStep (n := n) (m := m) (A := A) (B := B) (T := T) (K := K) S O y)

def rawStep : Measure S → Measure (S × WholeSample m A B T K) :=
  densityStep (wholeSampleMeasure m A B T K) (wholeJointDensity D)

variable {D} (P : Policy D)

include P in
theorem Policy.suffix : Suffix (rawStep D) := by
  haveI : SFinite (wholeSampleMeasure m A B T K) := by
    unfold wholeSampleMeasure
    infer_instance
  exact density_suffix (wholeSampleMeasure m A B T K)
    P.joint_measurable P.kernel_unit (fun _ => ENNReal.ofReal_lt_top)

include P in
theorem Policy.unchanged {μ ν : Measure S}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ε : ℝ} :
    DualBound (rawStep D μ) (rawStep D ν) ε ↔ DualBound μ ν ε :=
  P.suffix.retain measurable_fst
    (fun μ => actual_whole_raw_marginal D P.noise μ P.weight_positive P.joint_measurable)

variable {X O' : Type} [MeasurableSpace X]
    (D) (D' : CompleteRawStep (n := n) (m := m) (A := A) (B := B) (T := T) (K := K) X O' y)
    (p : S → X)

structure ReadsThrough : Prop where
  record : Measurable p
  sites : ∀ s j a, D.s s (D.U s) j a = D'.s (p s) (D'.U (p s)) j a
  bonds : ∀ s i e b, D.b s (D.U s) i e b = D'.b (p s) (D'.U (p s)) i e b
  trees : ∀ s i j t, D.t s (D.U s) i j t = D'.t (p s) (D'.U (p s)) i j t
  prediction : ∀ s R, D.Q s R = D'.Q (p s) R

variable {D D' p} (h : ReadsThrough D D' p)
include h

omit [MeasurableSpace (OriginalWholeTag944 m A B T)]
    [MeasurableSingletonClass (OriginalWholeTag944 m A B T)] in
theorem ReadsThrough.tag (s : S) (R : OriginalWholeTag944 m A B T) :
    wholeTagWeight D s R = wholeTagWeight D' (p s) R := by
  simp only [wholeTagWeight,originalWholeWeight944,h.sites,h.bonds,h.trees]

omit [MeasurableSpace (OriginalWholeTag944 m A B T)]
    [MeasurableSingletonClass (OriginalWholeTag944 m A B T)] in
theorem ReadsThrough.density (s : S) (v : WholeSample m A B T K) :
    wholeJointDensity D (s,v) = wholeJointDensity D' (p s,v) := by
  simp only [wholeJointDensity,h.tag,h.prediction]

include P in
theorem ReadsThrough.lift (P' : Policy D') (μ : Measure S)
    {a : S → ℝ≥0∞} (ha : Measurable a) [IsFiniteMeasure (μ.withDensity a)] :
    ((rawStep D μ).withDensity (fun z => a z.1)).map (Prod.map p id) =
      rawStep D' ((μ.withDensity a).map p) := by
  haveI : SFinite (wholeSampleMeasure m A B T K) := by
    unfold wholeSampleMeasure
    infer_instance
  exact project_weight μ (wholeSampleMeasure m A B T K) h.record ha P.joint_measurable
    P'.joint_measurable h.density

#print axioms XuGap.Forward.rawStep
#print axioms XuGap.Forward.Policy.suffix
#print axioms XuGap.Forward.Policy.unchanged
#print axioms XuGap.Forward.ReadsThrough
#print axioms XuGap.Forward.ReadsThrough.tag
#print axioms XuGap.Forward.ReadsThrough.density
#print axioms XuGap.Forward.ReadsThrough.lift

end XuGap.Forward
