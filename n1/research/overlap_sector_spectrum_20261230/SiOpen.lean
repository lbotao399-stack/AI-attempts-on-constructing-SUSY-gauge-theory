import SiCut

/-!
# A pair of open sets with mutually exclusive values
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorSymmetry SectorSpectrum SectorValue
namespace SectorSign
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {f : C(X,ℂ)} {σ : X ≃ₜ X}

theorem half [BorelSpace X] (p : MeasurePreserving σ μ μ)
    (s : ∀ x, f (σ x) = -f x) (L : ℂ →L[ℝ] ℝ) (q : 0 < μ {x | L (f x) ≠ 0}) :
    ∃ A B, Exchange μ f σ A B ∧ IsOpen A ∧ IsOpen B := by
  have a : IsOpen {x | 0 < L (f x)} := isOpen_lt continuous_const (L.continuous.comp f.continuous)
  have b : IsOpen {x | 0 < L (-f x)} :=
    isOpen_lt continuous_const (L.continuous.comp f.continuous.neg)
  have k (z : ℂ) (h : 0 < L z) : ¬ 0 < L (-z) := by rw [map_neg]; linarith
  have u : {x | L (f x) ≠ 0} ⊆ {x | 0 < L (f x)} ∪ {x | 0 < L (-f x)} := by
    intro x h
    rcases lt_or_gt_of_ne (show L (f x) ≠ 0 from h) with m|m
    · exact Or.inr (by rw [mem_setOf_eq,map_neg]; exact neg_pos.mpr m)
    · exact Or.inl m
  exact ⟨_,_,cut p s (P := fun z => 0 < L z) k a.measurableSet (q.trans_le (measure_mono u)),a,b⟩

theorem open_pair [BorelSpace X] (p : MeasurePreserving σ μ μ)
    (s : ∀ x, f (σ x) = -f x) (q : 0 < μ {x | f x ≠ 0}) :
    ∃ A B, Exchange μ f σ A B ∧ IsOpen A ∧ IsOpen B := by
  by_cases a : μ {x | (f x).re ≠ 0} = 0
  · apply half p s Complex.imCLM
    apply pos_iff_ne_zero.mpr
    intro b
    refine q.ne' (measure_mono_null ?_ (measure_union_null a b))
    intro x h
    by_cases e : (f x).re = 0
    · exact Or.inr (fun i => h (Complex.ext e i))
    · exact Or.inl e
  · exact half p s Complex.reCLM (pos_iff_ne_zero.mpr a)

#print axioms SectorSign.half
#print axioms SectorSign.open_pair
end SectorSign
