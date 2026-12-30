import GnRead

/-!
# Continuous integrable coefficients on the span of the elementary sections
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
variable [MeasurableSpace X] {μ : Measure X} {u v w : Code T X}

def Good (g : S ≃⋆ₐ[ℂ] C(X,ℂ)) (μ : Measure X) (Q : X → Fiber T)
    (u v : Code T X) : Prop :=
  Continuous (coeff Q u v) ∧ ∫ x, coeff Q u v x ∂μ = ⟪realize g u,realize g v⟫_ℂ

theorem interchange (h : Good g μ Q u v) : Good g μ Q v u := by
  have e : coeff Q v u = fun x => conj (coeff Q u v x) := by
    funext x
    letI := (Q x).normed
    letI := (Q x).inner
    exact (inner_conj_symm _ _).symm
  unfold Good
  rw [e,integral_conj,h.2,inner_conj_symm]
  exact ⟨h.1.star,rfl⟩

theorem with_zero (u : Code T X) : Good g μ Q u 0 := by
  have e : coeff Q u 0 = fun _ => 0 := by
    funext x
    letI := (Q x).normed
    letI := (Q x).inner
    rw [coeff,map_zero,inner_zero_right]
  unfold Good
  rw [e,map_zero,inner_zero_right,integral_zero]
  exact ⟨continuous_const,rfl⟩

theorem with_scalar (c : ℂ) (h : Good g μ Q u v) : Good g μ Q u (c • v) := by
  have e : coeff Q u (c • v) = fun x => c * coeff Q u v x := by
    funext x
    letI := (Q x).normed
    letI := (Q x).inner
    rw [coeff,map_smul,inner_smul_right]
    rfl
  unfold Good
  rw [e,integral_const_mul,h.2,map_smul,inner_smul_right]
  exact ⟨continuous_const.mul h.1,rfl⟩

theorem with_add [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ]
    (h : Good g μ Q u v) (k : Good g μ Q u w) : Good g μ Q u (v+w) := by
  have e : coeff Q u (v+w) = fun x => coeff Q u v x + coeff Q u w x := by
    funext x
    letI := (Q x).normed
    letI := (Q x).inner
    rw [coeff,map_add,inner_add_right]
    rfl
  unfold Good
  rw [e,integral_add (h.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (k.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      h.2,k.2,map_add,inner_add_right]
  exact ⟨h.1.add k.1,rfl⟩

#print axioms SectorIntegral.Good
#print axioms SectorIntegral.interchange
#print axioms SectorIntegral.with_zero
#print axioms SectorIntegral.with_scalar
#print axioms SectorIntegral.with_add
end SectorIntegral
