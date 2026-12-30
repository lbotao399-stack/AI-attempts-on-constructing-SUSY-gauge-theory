import SiCut

/-!
# A measurable half-plane cut partitions the whole nonzero locus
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

def upper (z : ℂ) : Prop := 0 < z.re ∨ z.re = 0 ∧ 0 < z.im

theorem opposite (z : ℂ) : upper z → ¬upper (-z) := by
  simp only [upper,Complex.neg_re,Complex.neg_im]
  rintro (h|⟨h,k⟩) (u|⟨u,w⟩) <;> linarith

theorem covers (z : ℂ) : upper z ∨ upper (-z) ↔ z ≠ 0 := by
  constructor
  · rintro h rfl
    simp [upper] at h
  · intro h
    rcases lt_trichotomy 0 z.re with p|p|p
    · exact Or.inl (Or.inl p)
    · rcases lt_trichotomy 0 z.im with k|k|k
      · exact Or.inl (Or.inr ⟨p.symm,k⟩)
      · exact (h (Complex.ext p.symm k.symm)).elim
      · exact Or.inr (Or.inr ⟨by rw [Complex.neg_re,← p,neg_zero],
          by rw [Complex.neg_im]; exact neg_pos.mpr k⟩)
    · exact Or.inr (Or.inl (by rw [Complex.neg_re]; exact neg_pos.mpr p))

theorem partition [BorelSpace X] (p : MeasurePreserving σ μ μ)
    (s : ∀ x, f (σ x) = -f x) (q : 0 < μ {x | f x ≠ 0}) :
    ∃ A B, Exchange μ f σ A B ∧ A ∪ B = {x | f x ≠ 0} := by
  have a : MeasurableSet {x | upper (f x)} := by
    have r : Measurable (fun x => (f x).re) := Complex.measurable_re.comp f.continuous.measurable
    have i : Measurable (fun x => (f x).im) := Complex.measurable_im.comp f.continuous.measurable
    exact (measurableSet_lt measurable_const r).union
      ((measurableSet_eq_fun r measurable_const).inter (measurableSet_lt measurable_const i))
  have e : {x | upper (f x)} ∪ {x | upper (-f x)} = {x | f x ≠ 0} :=
    Set.ext (fun x => covers (f x))
  exact ⟨_,_,cut p s opposite a (by rwa [e]),e⟩

#print axioms SectorSign.upper
#print axioms SectorSign.opposite
#print axioms SectorSign.covers
#print axioms SectorSign.partition
end SectorSign
