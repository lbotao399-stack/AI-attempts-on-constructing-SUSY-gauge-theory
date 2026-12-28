import XuGap.BorelLine
import XuGap.ReplacementBudget

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# A gauge-dependent spectral mark against the remaining source word

The cost uses the original normalized coefficient, including its
absolute value on configurations where other insertions occupy the
kernel. Only positive heights are removed.
-/

variable (r : XuGap.ActualU1FiniteRegulator)

abbrev Mark := r.gaugeConfig → ℝ → ℂ

structure AdmissibleMark (w : Mark r) (H K : ℝ) : Prop where
  measurable : ∀ s : r.gaugeConfig → ℝ, Measurable s → Measurable fun U => w U (s U)
  cap : 0 ≤ H
  slope : 0 ≤ K
  profile : ∀ U, CutProfile (positiveHeights r U) (w U) H K

def markedReading (w : Mark r) (x : SourceRow r) (y : Test r.slots) (l : List (Test r.slots))
    (U : r.gaugeConfig) : ℝ :=
  (∑ s ∈ positiveHeights r U, ‖w U s * lineAt U s (x U) y‖) *
    ‖weighted r centeredSource U (letters l)‖

theorem markedReading_nn (w : Mark r) (x : SourceRow r) (y : Test r.slots) (l : List (Test r.slots))
    (U : r.gaugeConfig) : 0 ≤ markedReading r w x y l U :=
  mul_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)

variable {w : Mark r} {x : SourceRow r} {H K L : ℝ}

theorem markedReading_measurable (a : AdmissibleMark r w H K) (hx : Measurable x)
    (y : Test r.slots) (l : List (Test r.slots)) : Measurable (markedReading r w x y l) := by
  let g : r.gaugeConfig → ℝ → ℝ :=
    fun U s => ‖w U s * ((x U ᵥ* measuredLine r U s) ⬝ᵥ y)‖
  have e : ∀ U, (∑ s ∈ positiveHeights r U, ‖w U s * lineAt U s (x U) y‖) =
      ∑ s ∈ positiveHeights r U, g U s := by
    intro U
    apply sum_congr rfl
    intro s hs
    have h := ((mem_heights r s).mp ((mem_positive r).mp hs).1).1
    simp only [g,measuredLine_eq r h,lineAt]
  have m : Measurable (fun U => ∑ s ∈ positiveHeights r U, g U s) := by
    apply measurable_positive_sum
    intro s hs
    exact ((a.measurable _ hs).mul
      ((measuredLine_entries r hs).bilinear hx (measurable_const (a := y)))).norm
  unfold markedReading
  simp only [e]
  exact m.mul ((centered_source_reading r).fixed (letters l)).continuous.measurable.norm

theorem markedReading_bound (a : AdmissibleMark r w H K) (b : HasRowBound r x L)
    (y : Test r.slots) (l : List (Test r.slots)) (U : r.gaugeConfig) :
    markedReading r w x y l U ≤ L * (H * (sourceFactor r U * markedResponse U y l) +
      K * (sourceFactor r U * replacementSum U y l)) := by
  by_cases h : gaugeDensity r.beta U = 0
  · rw [markedReading,reading_off r h,norm_zero,mul_zero,sourceFactor,h,zero_div,zero_mul,
      zero_mul,mul_zero,mul_zero,add_zero,mul_zero]
  have d := (marked_price h (a.profile U) (x U) y l).trans
    (mul_le_mul_of_nonneg_right (b.2 U h)
      (add_nonneg (mul_nonneg a.cap (marked_response_nn _ _ _))
        (mul_nonneg a.slope (replacement_sum_nn _ _ _))))
  rw [markedReading,weighted_apply,norm_mul,sourceFactor_norm,← sourceWordAt,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left d (sourceFactor_nn r U)).trans_eq (by ring)

#print axioms XuGap.OriginalMeasure.Occupied.markedReading_nn
#print axioms XuGap.OriginalMeasure.Occupied.markedReading_measurable
#print axioms XuGap.OriginalMeasure.Occupied.markedReading_bound

end XuGap.OriginalMeasure.Occupied
