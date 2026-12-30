import LiDensityClaim
import LiPositive

/-!
# Almost everywhere uniqueness is equivalent to uniqueness of the continuous density
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorSpectrum CyclicSpectrum
namespace SectorLInfinity
variable {T : Theory}

theorem density : DensityClaim := by
  intro T s X t y k m x S g μ b r o
  have u (E : T.H → T.U.smooth) (F : localPoly T →ₗ[ℂ] ℂ) (c : ℝ) :
      (∃! f : C(X,ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ c) ∧
        ∀ (A : localPoly T) (Z : S), SectorLimit.LiftFor T E A.val Z.val →
          F A = ∫ x, (f x : ℂ) * g Z x ∂μ) ↔
      ∃ f, Describes T g μ E F c f ∧ ∀ j, Describes T g μ E F c j → j =ᵐ[μ] f := by
    have a (f : C(X,ℝ)) (q : ∀ x, 0 ≤ f x ∧ f x ≤ c)
        (d : ∀ (A : localPoly T) (Z : S), SectorLimit.LiftFor T E A.val Z.val →
          F A = ∫ x, (f x : ℂ) * g Z x ∂μ) :
        Describes T g μ E F c f :=
      ⟨f.continuous.measurable.aemeasurable,.of_forall q,d⟩
    have h (f : X → ℝ) (q : Describes T g μ E F c f) :
        ∃ j : C(X,ℝ), (j : X → ℝ) =ᵐ[μ] f ∧ (∀ x, 0 ≤ j x ∧ j x ≤ c) ∧
          ∀ (A : localPoly T) (Z : S), SectorLimit.LiftFor T E A.val Z.val →
            F A = ∫ x, (j x : ℂ) * g Z x ∂μ := by
      obtain ⟨j,⟨e,w,_⟩,_⟩ := positive s g μ b r o f 0 c q.1 q.2.1
      refine ⟨j,e,w,fun A Z z => (q.2.2 A Z z).trans (integral_congr_ae ?_)⟩
      filter_upwards [e] with x l
      rw [l]
    constructor
    · rintro ⟨f,⟨w,d⟩,l⟩
      refine ⟨f,a f w d,fun j q => ?_⟩
      obtain ⟨v,e,z⟩ := h j q
      rw [l v z] at e
      exact e.symm
    · rintro ⟨f,w,l⟩
      obtain ⟨v,e,z⟩ := h f w
      exact ⟨v,z,fun j q => eq_of_ae (full_support g s b r)
        ((l j (a j q.1 q.2)).trans e.symm)⟩
  exact ⟨fun q E p F c z => (q E p F c z).trans (u E F c),
    fun q E p F c z => (q E p F c z).trans (u E F c).symm⟩

#print axioms SectorLInfinity.density
end SectorLInfinity
