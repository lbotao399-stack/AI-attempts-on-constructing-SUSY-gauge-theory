import XuGap.CompletePhysical
import XuGap.PartitionPositive
import XuGap.LeftDeletion

/-!
# Continuous undivided readings on the original compact configuration space

Only the product with the gauge density is extended. A nonempty
source is never divided by a pointwise vacuum.
-/

noncomputable section
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
open XuGap.ActualU1AdmittedPolarityU01 XuGap.ActualU1SourceWellDefinedU01
namespace XuGap.OriginalMeasure.Occupied.Mass

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)

theorem fixed_word {k : ℕ} (f : Fin k → Test r.slots) :
    Continuous (fun U : r.gaugeConfig => (gaugeDensity r.beta U : ℂ) *
      fieldKet U m (blade f)) := by
  simp only [field_read]
  exact actual_weighted_word_continuous r.beta m k (fun _ => f) continuous_const
    (fun U h => actual_slack_admitted r.beta U h)

theorem fixed_tail (a : Bra r.slots) (l : List (Test r.slots)) :
    Continuous (fun U : r.gaugeConfig => (gaugeDensity r.beta U : ℂ) *
      fieldKet U m (a * letters l)) := by
  induction a using CliffordAlgebra.right_induction generalizing l with
  | algebraMap c =>
    have h := (continuous_const (y := c)).mul (fixed_word r m l.get)
    simp only [← letters_blade,List.ofFn_get] at h
    simp only [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,map_smul,smul_eq_mul]
    simp only [mul_left_comm c] at h
    exact h
  | add a b ih jh =>
    simp only [add_mul,map_add,mul_add]
    exact (ih l).add (jh l)
  | mul_ι u a ih =>
    change Continuous (fun U : r.gaugeConfig => (gaugeDensity r.beta U : ℂ) *
      fieldKet U m (a * gen u * letters l))
    simp only [mul_assoc,← letters_cons]
    exact ih (u::l)

theorem fixed_field (a : Bra r.slots) :
    Continuous (fun U : r.gaugeConfig => (gaugeDensity r.beta U : ℂ) *
      fieldKet U m a) := by
  have hl : letters ([] : List (Test r.slots)) = 1 := rfl
  simpa only [hl,mul_one] using fixed_tail r m a []

theorem fixed_inserted (a : Bra r.slots) :
    Continuous (fun U : r.gaugeConfig => (gaugeDensity r.beta U : ℂ) *
      inserted U m a) :=
  fixed_field r masslessTuning (insertions (m:ℂ) (chargeBasis r.geometry.n) a)

#print axioms XuGap.OriginalMeasure.Occupied.Mass.fixed_word
#print axioms XuGap.OriginalMeasure.Occupied.Mass.fixed_tail
#print axioms XuGap.OriginalMeasure.Occupied.Mass.fixed_field
#print axioms XuGap.OriginalMeasure.Occupied.Mass.fixed_inserted

end XuGap.OriginalMeasure.Occupied.Mass
