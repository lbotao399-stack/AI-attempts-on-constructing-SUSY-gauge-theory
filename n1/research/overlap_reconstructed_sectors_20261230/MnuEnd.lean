import MnuSuff
import MnuUpper

/-!
# Finite menus of approximate left inverses with arbitrarily small failure mass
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
open ReconstructedSectors MeasurableSpace ProbabilityTheory
namespace SourcedLimits
variable {T : Theory}

variable {C : Central T} {A : Set (Sample T)} {r : A → C.Λ → (T.L × ℂ) →ₗ[ℂ] ℂ}


theorem dense_menu (l : LabelSpaces T) (a : EventTable C r) (ca : A.Countable)
    (p : ∀ᵐ x ∂C.μ, Separates T (fun i => r i x))
    {n m : ℕ} (b : Fin m → T.dim n × ℂ) (u : T.dim n →ₗ[ℂ] ℂ) (k : ℕ) :
    Batch C A (fun i => liftPair T n (b i)) (fun i => u (b i).1) k := by
  classical
  letI := ca.to_subtype
  choose D cnt den using fun s : Finset A => TopologicalSpace.exists_countable_dense (↥s → ℂ)
  letI (s : Finset A) := (cnt s).to_subtype
  let I := Σ s : Finset A, ↥(D s)
  apply cover_to_batch l a ca (fun i : I => i.1) (fun i => i.2.val)
  filter_upwards [p] with x hx
  obtain ⟨s,c,h⟩ := interpolate (fun j => r j x) hx u
  obtain ⟨w,v,o⟩ := near_inverse (fun (j : ↥s) i => r j.val x (liftPair T n (b i)))
    (fun i => u (b i).1) c (fun i => h (b i)) (den s) k
  refine ⟨⟨s,w,v⟩,fun i => ?_⟩
  rw [decode_apply]
  exact o i

theorem batch_necessary (l : LabelSpaces T) (h : FiniteTests C) : BatchTests C := by
  obtain ⟨A,hA,hc,r,a,p⟩ := h
  refine ⟨A,hA,hc,fun n => ?_⟩
  letI := l.dim_finite n
  let b := Module.finBasis ℂ (T.dim n × ℂ)
  let u := Module.finBasis ℂ (T.dim n)
  refine ⟨_,_,b,u,fun t k => ?_⟩
  exact dense_menu l a hA p b ((Finsupp.lapply t).comp u.repr.toLinearMap) k



theorem batches : BatchClaim := by
  intro T l f C h
  obtain ⟨F,g⟩ := h
  have e : BatchTests C ↔ FiniteTests C := ⟨batch_sufficient l f g,batch_necessary l⟩
  exact ⟨e.trans (grids l f C ⟨F,g⟩).1.symm,e⟩

#print axioms SourcedLimits.dense_menu
#print axioms SourcedLimits.batch_necessary
#print axioms SourcedLimits.batches
end SourcedLimits
