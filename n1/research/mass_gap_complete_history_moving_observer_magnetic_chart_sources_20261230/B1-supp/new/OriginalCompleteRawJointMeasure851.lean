import XuGap.ActualStationaryCompleteRawBoundedRead944
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! One actual complete raw conditional step adjoined to the SAME held
preweight law. No reverse normalization, and no Pfaffian in the marginal. -/
noncomputable section
namespace XuGap.OriginalCompleteRawJointMeasure851
open MeasureTheory
open scoped BigOperators ENNReal
open XuGap
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Site Link Config gaugeHaar)
open XuGap.ActualStationaryCompleteRawRead944
open XuGap.ActualStationaryCompleteRawBoundedRead944

variable {S V : Type*} [MeasurableSpace S] [MeasurableSpace V]

/-- Appending a genuine normalized conditional density preserves its held
marginal. This is used below on the actual whole-tag Haar roster. -/
theorem append_density_marginal (μ : Measure S) (ν : Measure V) [SFinite ν]
    (f : S × V → ℝ≥0∞) (hf : Measurable f)
    (hunit : ∀ x, ∫⁻ v, f (x,v) ∂ν = 1) :
    Measure.map Prod.fst ((μ.prod ν).withDensity f) = μ := by
  ext E hE
  rw [Measure.map_apply measurable_fst hE,
      withDensity_apply _ (measurable_fst hE),
      ←lintegral_indicator (measurable_fst hE)]
  rw [lintegral_prod _ (hf.indicator (measurable_fst hE)).aemeasurable]
  have h : (fun x => ∫⁻ v, (Prod.fst ⁻¹' E).indicator f (x,v) ∂ν)
      = E.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext x
    by_cases hx : x ∈ E
    · simp only [Set.indicator_of_mem hx]
      have hh : ∀ v : V, (x,v) ∈ Prod.fst ⁻¹' E := fun _ => hx
      simp only [Set.indicator_of_mem (hh _),hunit]
    · simp only [Set.indicator_of_not_mem hx]
      have hh : ∀ v : V, (x,v) ∉ Prod.fst ⁻¹' E := fun _ => hx
      simp only [Set.indicator_of_not_mem (hh _),lintegral_zero]
  rw [h]
  change (∫⁻ x, E.indicator 1 x ∂μ) = μ E
  exact lintegral_indicator_one hE

variable {n m : ℕ} {A B T : Type} [Fintype A] [Fintype B] [Fintype T]
variable {K : Type*} [Fintype K] {O : Type*} {y : ℝ}
variable [MeasurableSpace (OriginalWholeTag944 m A B T)]
  [MeasurableSingletonClass (OriginalWholeTag944 m A B T)]

abbrev WholeSample (m : ℕ) (A B T : Type) (K : Type*) :=
    OriginalWholeTag944 m A B T × (K → SU2)

def wholeSampleMeasure (m : ℕ) (A B T : Type) (K : Type*) [Fintype K]
    [MeasurableSpace (OriginalWholeTag944 m A B T)] :
    Measure (WholeSample m A B T K) :=
  Measure.count.prod (Measure.pi fun _ : K => gaugeHaar)

def wholeTagWeight (D : CompleteRawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=T) (K:=K) S O y)
    (x : S) (R : OriginalWholeTag944 m A B T) : ℝ :=
  originalWholeWeight944 (D.s x) (D.b x) (D.t x) (D.U x) R

def wholeJointDensity (D : CompleteRawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=T) (K:=K) S O y) :
    S × WholeSample m A B T K → ℝ≥0∞ :=
  fun p => ENNReal.ofReal (wholeTagWeight D p.1 p.2.1 *
    originalRawRosterDensity944 y (D.Q p.1 p.2.1) p.2.2)

omit [MeasurableSpace S] [MeasurableSpace (OriginalWholeTag944 m A B T)]
  [MeasurableSingletonClass (OriginalWholeTag944 m A B T)] in
theorem whole_tag_weight_unit
    (D : CompleteRawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=T) (K:=K) S O y)
    (x : S) : ∑ R, wholeTagWeight D x R = 1 := by
  unfold wholeTagWeight
  exact originalWholeWeightUnit944 (n:=n) (m:=m)
    (fun _ => D.s x (D.U x)) (fun _ => D.b x (D.U x))
    (fun _ => D.t x (D.U x))
    (fun _ j => D.hs x j) (fun _ i e => D.hb x i e)
    (fun _ i j => D.ht x i j) (D.U x)

theorem whole_joint_unit
    (D : CompleteRawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=T) (K:=K) S O y)
    (hy : 0 ≤ y)
    (hW : ∀ x R, 0 ≤ wholeTagWeight D x R)
    (hm : Measurable (wholeJointDensity D))
    (x : S) :
    ∫⁻ v, wholeJointDensity D (x,v) ∂wholeSampleMeasure m A B T K = 1 := by
  unfold wholeSampleMeasure
  have hx : Measurable (fun v : WholeSample m A B T K => wholeJointDensity D (x,v)) :=
    hm.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ hx.aemeasurable]
  have hR : ∀ R : OriginalWholeTag944 m A B T,
      (∫⁻ V : K → SU2, wholeJointDensity D (x,R,V) ∂(Measure.pi fun _ : K => gaugeHaar))
       = ENNReal.ofReal (wholeTagWeight D x R) := by
    intro R
    have hI : Integrable (fun V => originalRawRosterDensity944 y (D.Q x R) V)
        (Measure.pi fun _ : K => gaugeHaar) :=
      (raw_density_continuous y (D.Q x R)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    unfold wholeJointDensity
    rw [←ofReal_integral_eq_lintegral_ofReal (hI.const_mul (wholeTagWeight D x R))
      (Filter.Eventually.of_forall fun V => mul_nonneg (hW x R)
        (raw_density_nonnegative y hy (D.Q x R) V)), integral_const_mul,
      originalRawRosterUnit944 y hy,mul_one]
  simp_rw [hR]
  rw [lintegral_count,tsum_fintype,←ENNReal.ofReal_sum_of_nonneg
    (fun R _ => hW x R),whole_tag_weight_unit,ENNReal.ofReal_one]

theorem actual_whole_raw_marginal
    (D : CompleteRawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=T) (K:=K) S O y)
    (hy : 0 ≤ y) (μ : Measure S)
    (hW : ∀ x R, 0 ≤ wholeTagWeight D x R)
    (hm : Measurable (wholeJointDensity D)) :
    Measure.map Prod.fst
      ((μ.prod (wholeSampleMeasure m A B T K)).withDensity (wholeJointDensity D)) = μ :=
by
  letI : SFinite (wholeSampleMeasure m A B T K) := by
    unfold wholeSampleMeasure
    infer_instance
  exact append_density_marginal μ _ _ hm (whole_joint_unit D hy hW hm)

end XuGap.OriginalCompleteRawJointMeasure851
end
#print axioms XuGap.OriginalCompleteRawJointMeasure851.append_density_marginal
#print axioms XuGap.OriginalCompleteRawJointMeasure851.whole_tag_weight_unit
#print axioms XuGap.OriginalCompleteRawJointMeasure851.whole_joint_unit
#print axioms XuGap.OriginalCompleteRawJointMeasure851.actual_whole_raw_marginal
