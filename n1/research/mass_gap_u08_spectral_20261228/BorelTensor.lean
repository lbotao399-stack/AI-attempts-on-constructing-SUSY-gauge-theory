import XuGap.BorelFamily

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Original product-grid variation is Borel for measurable lists
-/

variable (r : XuGap.ActualU1FiniteRegulator)

theorem spectral_measurable {W : Family r} (h : wordBorel W)
    {xs l : List (SourceRow r)} (p : rowSetBorel xs) (q : rowSetBorel l) :
    Measurable (fun U =>
      spectralWords U (heights r U) (materialize l U) (materialize xs U) (W U)) := by
  induction xs generalizing W with
  | nil =>
    exact (wordBorel_rows h q).norm
  | cons x xs ih =>
    have a := p x List.mem_cons_self
    have b : rowSetBorel xs := fun y hy => p y (List.mem_cons_of_mem x hy)
    let F := fun U s => spectralWords U (heights r U) (materialize l U)
      (materialize xs U) (front (W U) (x U ᵥ* bAtom r U s))
    have e : ∀ U, spectralWords U (heights r U) (materialize l U)
        (materialize (x::xs) U) (W U) = ∑ s ∈ heights r U, F U s := by
      intro U
      rw [materialize_cons,spectralWords]
      apply sum_congr rfl
      intro s hs
      have d := ((mem_heights r s).mp hs).1
      simp only [F,bAtom_eq r d]
    simp only [e]
    apply measurable_height_sum
    intro s hs
    exact ih (wordBorel_projection h a hs) b

def multiVariation (W : Family r) (xs l : List (SourceRow r)) (U : r.gaugeConfig) :=
  spectralWords U (heights r U) (materialize l U) (materialize xs U) (weighted r W U)

theorem multi_measurable {W : Family r} (h : FiniteReading r (weighted r W))
    {xs l : List (SourceRow r)} (p : rowSetBorel xs) (q : rowSetBorel l) :
    Measurable (multiVariation r W xs l) :=
  spectral_measurable r (wordBorel_of_finite h) p q

theorem multi_nonneg (W : Family r) (xs l : List (SourceRow r)) (U : r.gaugeConfig) :
    0 ≤ multiVariation r W xs l U := spectralWords_nn _ _ _ _ _

theorem multi_zero (W : Family r) (xs l : List (SourceRow r))
    {U : r.gaugeConfig} (h : gaugeDensity r.beta U = 0) :
    multiVariation r W xs l U = 0 := by
  rw [multiVariation,weighted,spectralWords_scale,scalarWeight,h,Complex.ofReal_zero,
    zero_div,norm_zero,zero_mul]

theorem one_mark (W : Family r) (x : SourceRow r) (l : List (SourceRow r)) (U : r.gaugeConfig) :
    multiVariation r W [x] l U = variation r W x (materialize l U) U := by
  exact single_subcase U (heights r U) (materialize l U) (x U) (weighted r W U)

#print axioms XuGap.OriginalMeasure.Occupied.spectral_measurable
#print axioms XuGap.OriginalMeasure.Occupied.multi_measurable
#print axioms XuGap.OriginalMeasure.Occupied.multi_nonneg
#print axioms XuGap.OriginalMeasure.Occupied.multi_zero
#print axioms XuGap.OriginalMeasure.Occupied.one_mark

end XuGap.OriginalMeasure.Occupied
