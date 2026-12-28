import XuGap.BorelTotal
import XuGap.BorelWords
import XuGap.PositiveBudget

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Total variation on an arbitrary flag under the actual link measure

Include all distinct squared heights, even the origin, before applying
a physical cutoff. Only the first measured row requires a pointwise
length cap. The remaining chiral list has no orthogonality requirement.
-/

open MeasureTheory
variable (r : XuGap.ActualU1FiniteRegulator)

def variation (W : Family r) (x : SourceRow r) (l : List (Test r.slots))
    (U : r.gaugeConfig) : ℝ :=
  ∑ s ∈ heights r U, ‖readingAt r W x l U s‖

theorem variation_nonneg (W : Family r) (x : SourceRow r) (l : List (Test r.slots))
    (U : r.gaugeConfig) : 0 ≤ variation r W x l U :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem variation_measurable {W : Family r} (hW : FiniteReading r (weighted r W))
    {x : SourceRow r} (hx : Measurable x) (l : List (Test r.slots)) :
    Measurable (variation r W x l) :=
  measurable_height_sum r (F := fun U s => ‖readingAt r W x l U s‖)
    fun _ hs => (reading_measurable r hW hx l hs).norm

theorem variation_point (x : SourceRow r) (l : List (Line r.geometry.n)) (U : r.gaugeConfig) :
    variation r centeredSource x (l.map Line.row) U ≤
      rowLength (x U) * traceRoot (activePairs r U) l := by
  simp only [variation,reading_norm,← Finset.mul_sum]
  exact reading_envelope r U l (x U) _

def HasRowBound (x : SourceRow r) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ U : r.gaugeConfig, gaugeDensity r.beta U ≠ 0 → rowLength (x U) ≤ L

theorem fixed_bound (x : Test r.slots) : HasRowBound r (fun _ => x) (rowLength x) :=
  ⟨rowLength_nn _,fun _ _ => le_rfl⟩

theorem variation_budget {x : SourceRow r} {L : ℝ} (b : HasRowBound r x L)
    (l : List (Line r.geometry.n)) (S : Set r.gaugeConfig) :
    Budget ((linkMeasure r.geometry.n).restrict S)
      (variation r centeredSource x (l.map Line.row)) (L * traceRoot (pairIntegral r S) l) := by
  obtain ⟨u,v⟩ := trace_integral (actual_first_pairs r S) l
  apply ((Budget.of_integral u v).scale b.1).weaken
  intro U
  by_cases h : gaugeDensity r.beta U = 0
  · rw [variation,off_heights r h,sum_empty]
    exact mul_nonneg b.1 (traceRoot_nn _ _)
  exact (variation_point r x l U).trans (mul_le_mul_of_nonneg_right (b.2 U h) (traceRoot_nn _ _))

theorem integrated_variation {x : SourceRow r} {L : ℝ} (hx : Measurable x)
    (b : HasRowBound r x L) (l : List (Line r.geometry.n)) (S : Set r.gaugeConfig) :
    IntegrableOn (variation r centeredSource x (l.map Line.row)) S (linkMeasure r.geometry.n) ∧
    (∫ U in S, variation r centeredSource x (l.map Line.row) U ∂linkMeasure r.geometry.n) ≤
      L * traceRoot (pairIntegral r S) l :=
  (variation_budget r b l S).integrate
    (variation_measurable r (centered_source_reading r) hx _) (variation_nonneg r _ _ _)

#print axioms XuGap.OriginalMeasure.Occupied.variation_nonneg
#print axioms XuGap.OriginalMeasure.Occupied.variation_measurable
#print axioms XuGap.OriginalMeasure.Occupied.variation_point
#print axioms XuGap.OriginalMeasure.Occupied.fixed_bound
#print axioms XuGap.OriginalMeasure.Occupied.variation_budget
#print axioms XuGap.OriginalMeasure.Occupied.integrated_variation

end XuGap.OriginalMeasure.Occupied
