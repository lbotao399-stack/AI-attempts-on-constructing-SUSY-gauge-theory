import DtrClaim

/-!
# Certificates are read entirely in the mixture
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal ENNReal
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors
open TopologicalSpace
open ReconstructedSectors
namespace SourcedLimits
variable {T : Theory}

variable {C : Central T} {A : Set (Sample T)} {r : A → C.Λ → (T.L × ℂ) →ₗ[ℂ] ℂ}

def decode (s : Finset A) (c : ↥s → ℂ) (r : A → C.Λ → (T.L × ℂ) →ₗ[ℂ] ℂ)
    (x : C.Λ) : (T.L × ℂ) →ₗ[ℂ] ℂ :=
  ∑ j : ↥s, c j • r j.val x

theorem decode_apply (s : Finset A) (c : ↥s → ℂ) (x : C.Λ) (b : T.L × ℂ) :
    decode (C := C) s c r x b = ∑ j : ↥s, c j * r j.val x b := by
  simp [decode,LinearMap.sum_apply]

theorem local_formula (a : EventTable C r) (s : Finset A) (c : ↥s → ℂ) (b : T.L × ℂ) (z : ℂ) :
    Integrable (fun x => decode (C := C) s c r x b - z) C.μ ∧
    ∀ D, MeasurableSet D → (∫ x in D, decode (C := C) s c r x b - z ∂C.μ) =
      (∑ j : ↥s, c j * eventValue C D j.val.val b) - C.μ.real D • z := by
  letI := C.prob
  have k (j : ↥s) := (a j.val b).1.const_mul (c j)
  have u := integrable_finset_sum Finset.univ (fun j _ => k j)
  simp only [decode_apply]
  refine ⟨u.sub (integrable_const z),fun D d => ?_⟩
  rw [integral_sub u.integrableOn (integrable_const z),setIntegral_const,
    integral_finset_sum _ (fun j _ => (k j).integrableOn)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul,(a j.val b).2 D d]

#print axioms SourcedLimits.decode
#print axioms SourcedLimits.decode_apply
#print axioms SourcedLimits.local_formula
end SourcedLimits
