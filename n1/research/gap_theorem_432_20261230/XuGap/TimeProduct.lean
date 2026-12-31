import XuGap.EnergyCompression
import XuGap.TimeApproximation
import XuGap.TimeWord

/-!
# Identifying equal-time products by compact time smearing

At fixed transfer cutoff remove the time regularization. At fixed
regularization remove the transfer cutoff. Both calculations are
in energy seminorms before external compression.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {D H : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {E : EnergyPieces D H}

variable {ι : Type*} {m n : ℕ} {C : ℝ} {b : ContDiffBump (0 : ℝ)}
    (T : SeparatedFields ι E m C b)

def SeparatedFields.smoothWord (f : ι → TimeTest) (l : List ι) : Module.End ℂ D :=
  (l.map fun i => (T.field i).smear (f i)).prod

theorem SeparatedFields.word_apply (f : TimeTest) (l : List ι) (K : ℝ) :
    T.word f l K = T.smoothWord (fun _ => timeDilate f K) l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [T.word_cons,Pi.mul_apply,ih]
    simp only [SeparatedFields.smoothWord,List.map_cons,List.prod_cons,TimeField.scaled]

def SeparatedFields.AtTimeZero (l : List ι) (a : EnergyInput E n) (U : H →L[ℂ] H) : Prop :=
  ∀ v, Tendsto (fun k : ℕ =>
    E.read n (T.word timeLow l (2^(k+firstShell n)) (a.includeBand v))) atTop (𝓝 (U v))

theorem SeparatedFields.zero_of_tail (l : List ι) (a : EnergyInput E n) (U : H →L[ℂ] H)
    (M : ℝ) (ht : ∀ k : ℕ, ∀ v,
      ‖E.read n (T.word timeLow l (2^(k+firstShell n)) (a.includeBand v)) - U v‖ ≤
        M*(1/2)^k * ‖v‖) : T.AtTimeZero l a U := by
  intro v
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ht k v) ?_
  simpa only [mul_zero,zero_mul] using ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul M).mul_const ‖v‖

variable [CompleteSpace H]

end XuGap
