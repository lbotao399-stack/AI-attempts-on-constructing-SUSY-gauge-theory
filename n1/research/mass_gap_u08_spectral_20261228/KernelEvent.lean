import XuGap.IntegratedStability

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The kernel is an atom of the full low window

At a positive threshold δ, low means at least one singular value
strictly below δ. Its complement retains equality at the threshold.
At δ = 0 the convention extends the window by the exact kernel.
-/

variable (r : XuGap.ActualU1FiniteRegulator)

def kernelMark := hitMark r {0}

def singularWindow (δ : ℝ) : Set ℝ := {0} ∪ Set.Ioo 0 (δ^2)

def singularMark (δ : ℝ) := hitMark r (singularWindow δ)

theorem singularWindow_measurable (δ : ℝ) : MeasurableSet (singularWindow δ) :=
  (measurableSet_singleton _).union measurableSet_Ioo

theorem singularMark_borel (δ : ℝ) : tupleBorel r (singularMark r δ) :=
  hit_borel r _ (singularWindow_measurable δ)

theorem kernelMark_borel : tupleBorel r (kernelMark r) := hit_borel r _ (measurableSet_singleton _)

theorem window_on_grid {U : r.gaugeConfig} {t : List ℝ} {δ : ℝ}
    (hδ : 0 < δ) (e : ∀ s ∈ t, s ∈ heights r U) :
    hit (singularWindow δ) t ↔ ∃ s ∈ t, Real.sqrt s < δ := by
  constructor
  · rintro ⟨s,a,h⟩
    refine ⟨s,a,(Real.sqrt_lt' hδ).mpr ?_⟩
    rcases h with h|h
    · rw [Set.mem_singleton_iff.mp h]
      exact pow_pos hδ _
    · exact h.2
  · rintro ⟨s,a,h⟩
    refine ⟨s,a,?_⟩
    rcases (heights_unit r (e s a)).1.eq_or_lt with k|k
    · exact Or.inl (Set.mem_singleton_iff.mpr k.symm)
    · exact Or.inr ⟨k,(Real.sqrt_lt' hδ).mp h⟩

theorem window_hit (δ : ℝ) (t : List ℝ) :
    hit (singularWindow δ) t ↔ hit {0} t ∨ hit (Set.Ioo 0 (δ^2)) t := by
  constructor
  · rintro ⟨s,h,a|a⟩
    · exact Or.inl ⟨s,h,a⟩
    · exact Or.inr ⟨s,h,a⟩
  · rintro (⟨s,h,a⟩|⟨s,h,a⟩)
    · exact ⟨s,h,Or.inl a⟩
    · exact ⟨s,h,Or.inr a⟩

theorem window_kernel_error (δ : ℝ) (U : r.gaugeConfig) (t : List ℝ) :
    ‖singularMark r δ U t - kernelMark r U t‖ ≤ ‖nearMark r (δ^2) U t‖ := by
  by_cases h : hit {0} t <;> by_cases g : hit (Set.Ioo 0 (δ^2)) t <;>
    simp [singularMark,kernelMark,nearMark,hitMark,window_hit,h,g]

#print axioms XuGap.OriginalMeasure.Occupied.singularWindow_measurable
#print axioms XuGap.OriginalMeasure.Occupied.singularMark_borel
#print axioms XuGap.OriginalMeasure.Occupied.kernelMark_borel
#print axioms XuGap.OriginalMeasure.Occupied.window_on_grid
#print axioms XuGap.OriginalMeasure.Occupied.window_hit
#print axioms XuGap.OriginalMeasure.Occupied.window_kernel_error

end XuGap.OriginalMeasure.Occupied
