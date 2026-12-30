import XuGap.ForwardAppend

/-!
# The signed observer is the complete raw read on the same record

First integrate the conditional probability, only then expand it into
the original ordered finite sum and Haar reads.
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

variable {D} (P : Policy D)
include P

omit [MeasurableSpace (OriginalWholeTag944 m A B T)]
    [MeasurableSingletonClass (OriginalWholeTag944 m A B T)] in
theorem Policy.density_smul (x : S) (R : OriginalWholeTag944 m A B T) (V : K → SU2) (f : ℂ) :
    (wholeJointDensity D (x,R,V)).toReal • f =
      f * (originalRawRosterDensity944 y (D.Q x R) V : ℂ) * (wholeTagWeight D x R : ℂ) := by
  rw [wholeJointDensity,ENNReal.toReal_ofReal (mul_nonneg (P.weight_positive x R)
    (raw_density_nonnegative y P.noise _ _)),Complex.real_smul,Complex.ofReal_mul]
  ring

theorem Policy.conditional_integral (x : S) {F : WholeSample m A B T K → ℂ} {M : ℝ}
    (hf : Measurable F) (hb : ∀ z, ‖F z‖ ≤ M) :
    (∫ z, F z ∂conditional D x) =
      ∑ R, (∫ V, F (R,V) * (originalRawRosterDensity944 y (D.Q x R) V : ℂ)
        ∂(Measure.pi fun _ : K => gaugeHaar)) * (wholeTagWeight D x R : ℂ) := by
  haveI := P.conditional_probability x
  have ht : ∀ᵐ z ∂wholeSampleMeasure m A B T K, wholeJointDensity D (x,z) < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hi := (integrable_withDensity_iff_integrable_smul' (P.conditional_measurable x) ht).mp
    (bounded_integral (conditional D x) hf hb)
  rw [conditional,integral_withDensity_eq_integral_toReal_smul (P.conditional_measurable x) ht]
  unfold wholeSampleMeasure at hi ⊢
  rw [integral_prod _ hi,integral_count]
  refine Finset.sum_congr rfl fun R _ => ?_
  simp only [P.density_smul,integral_mul_const]

theorem Policy.original_signed (x : S) {F : O → ℂ} {M : ℝ}
    (hf : Measurable (fun z : WholeSample m A B T K => F (D.out x z.1 z.2)))
    (hb : ∀ R V, ‖F (D.out x R V)‖ ≤ M) :
    (∫ z, F (D.out x z.1 z.2) ∂conditional D x) = D.read F x :=
  P.conditional_integral x hf fun z => hb z.1 z.2

#print axioms XuGap.Forward.Policy.density_smul
#print axioms XuGap.Forward.Policy.conditional_integral
#print axioms XuGap.Forward.Policy.original_signed

end XuGap.Forward
