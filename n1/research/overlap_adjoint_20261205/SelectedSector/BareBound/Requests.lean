import BareBound.Rows

/-! Arbitrary mixtures and Borel restrictions are allowed at the original request slots, without a change in their order, phase or vacuum. -/
namespace XuGap.BareBound
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 MeasureTheory
open TreePaths (edges slice haar retained)
open WeightedTree (reading partition)
variable {l p : ℕ} [NeZero l] [NeZero p] (σ : Site p → Equiv.Perm (Fin 4))
    (odd : l = 2*(l/2)+1)
    (g : 2 ≤ l*p) (e : Even (l*p)) (a : ℝ) (ha : 0 < a) (β : ℝ) (hβ : 0 ≤ β)
    (q : ActualU1FiniteSourceRequest ⟨⟨l*p,g,e⟩,a,ha,β,hβ⟩)

omit [NeZero l] [NeZero p] in
theorem restrict {n : ℕ} {w : Config n → Slot n → ℂ} (r : BoundedRow w)
    {s : Set (Config n)} (hs : MeasurableSet s) :
    BoundedRow (fun U i => s.indicator (fun A => w A i) U) := by
  obtain ⟨w',C,hC⟩ := r
  refine ⟨fun i => (w' i).indicator hs,max 0 C,?_⟩
  intro U i
  dsimp only
  by_cases h : U ∈ s
  · rw [Set.indicator_of_mem h]
    exact (hC U i).trans (le_max_right _ _)
  rw [Set.indicator_of_notMem h,norm_zero]
  exact le_max_left _ _

include odd in
theorem original (r : ∀ i, BoundedRow (fun A => q.rows A i)) :
    Integrable (reading β masslessTuning σ q.rows) (WeightedTree.law σ l) ∧
    (∫ v, partition β masslessTuning (slice (edges σ l) v)
      ∂haar (retained (edges σ l))) = actualU1VacuumDenominator ⟨⟨l*p,g,e⟩,a,ha,β,hβ⟩ ∧
    0 < (actualU1VacuumDenominator ⟨⟨l*p,g,e⟩,a,ha,β,hβ⟩).re ∧
    (∫ t, ∫ v, reading β masslessTuning σ q.rows (t,v)
        ∂haar (retained (edges σ l)) ∂haar (edges σ l)) =
      actualU1SourceFunctional _ q * actualU1VacuumDenominator ⟨⟨l*p,g,e⟩,a,ha,β,hβ⟩ := by
  choose C hC using fun i => (r i).2
  have h' := source σ odd g e a ha β hβ q (fun i => (r i).1)
    (B:=C) (fun A i => hC i A)
  have w := (slice_vacuum σ odd β masslessTuning).2
  let R : ActualU1FiniteRegulator := ⟨⟨l*p,g,e⟩,a,ha,β,hβ⟩
  refine ⟨h'.1,w,actualU2_original_denominator_positive R,?_⟩
  rw [h'.2.2.2.2.1,w]
  exact (div_mul_cancel₀ _ (actualU2_original_denominator_nonzero R)).symm

end
end XuGap.BareBound
#print axioms XuGap.BareBound.restrict
#print axioms XuGap.BareBound.original
