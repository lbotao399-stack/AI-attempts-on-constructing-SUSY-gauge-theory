import XuGap.ForwardKernel
import XuGap.ForwardLaw

/-!
# Forward raw draws with exact preservation of the complete prefix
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

variable {N : ℕ} (H : Law N S)

def Law.raw (P : Policy D) : Law N (S × WholeSample m A B T K) :=
  H.extend ((H.μ.prod (wholeSampleMeasure m A B T K)).withDensity (wholeJointDensity D))
    (actual_whole_raw_marginal D P.noise H.μ P.weight_positive P.joint_measurable)

theorem raw_prefix (P : Policy D) :
    (H.raw D P).μ.map Prod.fst = H.μ :=
  actual_whole_raw_marginal D P.noise H.μ P.weight_positive P.joint_measurable

def conditional (x : S) : Measure (WholeSample m A B T K) :=
  (wholeSampleMeasure m A B T K).withDensity fun z => wholeJointDensity D (x,z)

variable {D} (P : Policy D)
include P

theorem Policy.conditional_measurable (x : S) :
    Measurable (fun z => wholeJointDensity D (x,z)) :=
  P.joint_measurable.comp (measurable_const.prodMk measurable_id)

theorem Policy.conditional_probability (x : S) : IsProbabilityMeasure (conditional D x) := by
  constructor
  rw [conditional,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact P.kernel_unit x

/-- A bounded signed observer may read the held prefix and every new tag and link. -/
theorem append_integral {F : S × WholeSample m A B T K → ℂ} {M : ℝ}
    (hf : Measurable F) (hb : ∀ z, ‖F z‖ ≤ M) :
    (∫ z, F z ∂(H.raw D P).μ) =
      ∫ x, ∫ z, F (x,z) ∂conditional D x ∂H.μ := by
  haveI := H.probability
  haveI := (H.raw D P).probability
  let ν := wholeSampleMeasure m A B T K
  haveI : SFinite ν := by
    unfold ν wholeSampleMeasure
    infer_instance
  have ht : ∀ᵐ z ∂H.μ.prod ν, wholeJointDensity D z < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hi := (integrable_withDensity_iff_integrable_smul' P.joint_measurable ht).mp
    (bounded_integral (H.raw D P).μ hf hb)
  change (∫ z, F z ∂(H.μ.prod ν).withDensity (wholeJointDensity D)) = _
  rw [integral_withDensity_eq_integral_toReal_smul P.joint_measurable ht,integral_prod _ hi]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
    (integral_withDensity_eq_integral_toReal_smul (P.conditional_measurable x)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (fun z => F (x,z))).symm)

#print axioms XuGap.Forward.Law.raw
#print axioms XuGap.Forward.raw_prefix
#print axioms XuGap.Forward.conditional
#print axioms XuGap.Forward.Policy.conditional_measurable
#print axioms XuGap.Forward.Policy.conditional_probability
#print axioms XuGap.Forward.append_integral

end XuGap.Forward
