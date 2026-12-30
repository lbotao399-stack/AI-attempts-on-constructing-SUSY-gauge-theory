import GnIntegralCore

/-!
# The integrated Gram kernel of all finite sections equals the physical Gram kernel
-/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open SectorSpectrum SectorGNS
namespace SectorIntegral
variable {T : Theory} {X : Type} [TopologicalSpace X]

variable {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} {g : S ≃⋆ₐ[ℂ] C(X,ℂ)}
variable {Q : X → Fiber T}
variable [MeasurableSpace X] {μ : Measure X}

theorem weighted_basic (h : Sections T g μ Q) (f k : C(X,ℂ)) (A B : localPoly T) :
    Good g μ Q (basic f A) (basic k B) := by
  have e : coeff Q (basic f A) (basic k B) =
      fun x => conj (f x) * k x * pair (Q x) A B := by
    funext x
    letI := (Q x).normed
    letI := (Q x).inner
    rw [coeff,at_basic,at_basic,inner_smul_left,inner_smul_right,mul_assoc]
    rfl
  have j := h.2.2.2.2 A B (g.symm f) (g.symm k)
  rw [g.apply_symm_apply,g.apply_symm_apply] at j
  unfold Good
  rw [e,on_basic,on_basic]
  exact ⟨(f.continuous.star.mul k.continuous).mul (h.1 A B),j⟩

variable [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ]

theorem extend_right (u : Code T X) (h : ∀ f A, Good g μ Q u (basic f A)) :
    ∀ v, Good g μ Q u v :=
  generate (with_zero u) (fun _ _ => with_add) (fun c _ => with_scalar c) h

theorem all_good (h : Sections T g μ Q) (u v : Code T X) :
    Good g μ Q u v := by
  refine extend_right u ?_ v
  intro k B
  apply interchange
  exact extend_right _ (fun f A => weighted_basic h k f B A) u

#print axioms SectorIntegral.weighted_basic
#print axioms SectorIntegral.extend_right
#print axioms SectorIntegral.all_good
end SectorIntegral
