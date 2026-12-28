import XuGap.SmallOriginal

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Every fixed spectator list in the original finite source domain

For any certified coefficient functional, the response is taken
after weighting. The all-rank statement applies to raw and centered
sources separately and does not require a chiral spectator basis.
-/

open MeasureTheory Filter Topology
variable (r : XuGap.ActualU1FiniteRegulator) {W : Family r}

def responseLength (W : Family r) (l : List (Test r.slots)) (U : r.gaugeConfig) : ℝ :=
  rowLength (response (weighted r W U) l)

theorem response_continuous (hW : FiniteReading r (weighted r W)) (l : List (Test r.slots)) :
    Continuous (responseLength r W l) := by
  unfold responseLength rowLength rowPower
  apply Real.continuous_sqrt.comp
  apply continuous_finset_sum
  intro i _
  exact Complex.continuous_normSq.comp (hW.fixed (letters (unitRow i :: l))).continuous

theorem response_integrable (hW : FiniteReading r (weighted r W)) (l : List (Test r.slots))
    (S : Set r.gaugeConfig) :
    IntegrableOn (responseLength r W l) S (linkMeasure r.geometry.n) := by
  letI := links_probability r.geometry.n
  exact ((response_continuous r hW l).integrable_of_hasCompactSupport
    (μ := linkMeasure r.geometry.n) (HasCompactSupport.of_compactSpace _)).integrableOn

variable {x : SourceRow r} {L : ℝ}

theorem response_bound (W : Family r) (b : HasRowBound r x L)
    (l : List (Test r.slots)) (U : r.gaugeConfig) :
    variation r W x l U ≤ L * responseLength r W l U := by
  by_cases h : gaugeDensity r.beta U = 0
  · rw [variation,off_heights r h,sum_empty]
    exact mul_nonneg b.1 (rowLength_nn _)
  exact (measured_variation h (heights r U) (weighted r W U) (x U) l).trans
    (mul_le_mul_of_nonneg_right (b.2 U h) (rowLength_nn _))

theorem full_integrated (hW : FiniteReading r (weighted r W))
    (hx : Measurable x) (b : HasRowBound r x L) (l : List (Test r.slots))
    (S : Set r.gaugeConfig) :
    IntegrableOn (variation r W x l) S (linkMeasure r.geometry.n) ∧
      (∫ U in S, variation r W x l U ∂linkMeasure r.geometry.n) ≤
        L * (∫ U in S, responseLength r W l U ∂linkMeasure r.geometry.n) := by
  have h := dominated_budget (variation_measurable r hW hx l) (variation_nonneg r W x l)
    ((response_integrable r hW l S).const_mul L) (response_bound r W b l)
  rwa [integral_const_mul] at h

theorem full_punctured (hW : FiniteReading r (weighted r W))
    (hx : Measurable x) (b : HasRowBound r x L) (l : List (Test r.slots))
    (S : Set r.gaugeConfig) :
    Tendsto (fun d => ∫ U in S, smallVariation r W x l d U ∂linkMeasure r.geometry.n)
      (𝓝 0) (𝓝 0) :=
  small_at_fixed_regulator r hW hx l S (full_integrated r hW hx b l S).1

#print axioms XuGap.OriginalMeasure.Occupied.response_continuous
#print axioms XuGap.OriginalMeasure.Occupied.response_integrable
#print axioms XuGap.OriginalMeasure.Occupied.response_bound
#print axioms XuGap.OriginalMeasure.Occupied.full_integrated
#print axioms XuGap.OriginalMeasure.Occupied.full_punctured

end XuGap.OriginalMeasure.Occupied
