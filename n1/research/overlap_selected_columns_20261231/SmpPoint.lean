import SmpClaim
import MnuResult
import MnuSuff

/-!
# A single finite-dimensional decoder excludes scalar aliases
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits ReconstructedSectors Module
namespace SectorTests

variable {M : Mixture} {S : Schwinger} {G : Points} {o : Ops}
variable {C : Central M.T} {A : Set (Sample M.T)}

variable {r : A → C.Λ → (M.T.L × ℂ) →ₗ[ℂ] ℂ}

def Detects (M : Mixture) {n : ℕ} (L : Coeff n →ₗ[ℂ] Label.dim n)
    {ι : Type} (f : ι → (M.T.L × ℂ) →ₗ[ℂ] ℂ) : Prop :=
  ∀ w c, (∀ j, f j (readout M L (w,c)) = 0) → w = 0

theorem point (l : LabelSpaces M.T) (a : EventTable C r) (ca : A.Countable)
    {n : ℕ} (L : Coeff n →ₗ[ℂ] Label.dim n)
    (h : ∀ t : Fin (count n), ∀ k, Report C A
        (fun i => readout M L (Module.finBasis ℂ (Coeff n × ℂ) i))
        (fun i => (Module.finBasis ℂ (Coeff n × ℂ) i).1 t) k) :
    ∀ᵐ x ∂C.μ, Detects M L (fun j => r j x) := by
  have d : ∀ t : Fin (count n), ∀ k, Batch C A
        (fun i => readout M L (Module.finBasis ℂ (Coeff n × ℂ) i))
        (fun i => (Module.finBasis ℂ (Coeff n × ℂ) i).1 t) k := by
    simpa only [Report,Batch,failure_sum] using h
  have q := ae_all_iff.mpr fun t => ae_all_iff.mpr fun k => batch_to_pointwise ca l a (d t k)
  filter_upwards [q] with x hx
  intro w c e
  funext t
  choose s u hu using hx t
  let f := fun k => (decode (C := C) (s k) (u k) r x).comp (readout M L)
  let z := (LinearMap.proj t : Coeff n →ₗ[ℂ] ℂ).comp (LinearMap.fst ℂ (Coeff n) ℂ)
  change z (w,c) = 0
  apply determine (Module.finBasis ℂ (Coeff n × ℂ)) f z hu (w,c)
  intro k
  change decode (C := C) (s k) (u k) r x (readout M L (w,c)) = 0
  rw [decode_apply]
  exact Finset.sum_eq_zero (fun j _ => by rw [e j.val, mul_zero])

#print axioms SectorTests.Detects
#print axioms SectorTests.point
end SectorTests
