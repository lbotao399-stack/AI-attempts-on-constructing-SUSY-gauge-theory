import MnuLower

/-!
# Finite menus separate all label coordinates on a common full set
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

theorem batch_pointwise (ca : A.Countable) (l : LabelSpaces T) {n m d : ℕ} (a : EventTable C r)
    (b : Basis (Fin m) ℂ (T.dim n × ℂ)) (u : Basis (Fin d) ℂ (T.dim n))
    (h : ∀ t k, Batch C A (fun i => liftPair T n (b i)) (fun i => u.repr (b i).1 t) k) :
    ∀ᵐ x ∂C.μ, ∀ V ∈ T.dim n, ∀ c : ℂ, (∀ j, r j x (V,c) = 0) → V = 0 := by
  have q := ae_all_iff.mpr fun t => ae_all_iff.mpr fun k => batch_to_pointwise ca l a (h t k)
  filter_upwards [q] with x hx
  intro V hV c e
  let W : T.dim n × ℂ := (⟨V,hV⟩,c)
  have l : W.1 = 0 := by
    apply u.repr.injective
    rw [map_zero]
    ext t
    choose s w hq using hx t
    let f := fun k => (decode (C := C) (s k) (w k) r x).comp (liftPair T n)
    let z := ((Finsupp.lapply t).comp u.repr.toLinearMap).comp (LinearMap.fst ℂ (T.dim n) ℂ)
    change z W = 0
    apply determine b f z hq W
    intro k
    change decode (C := C) (s k) (w k) r x (V,c) = 0
    rw [decode_apply]
    exact Finset.sum_eq_zero (fun j _ => by rw [e j.val, mul_zero])
  exact congrArg Subtype.val l

theorem batch_sufficient (l : LabelSpaces T) (f : Fields T) {F : C.Λ → Sector T} (g : Fibres C F)
    (h : BatchTests C) : FiniteTests C := by
  obtain ⟨A,i,p,r⟩ := h
  have a := samples_table f g p
  refine ⟨A,i,p,_,a,?_⟩
  have q : ∀ᵐ x ∂C.μ, ∀ n, ∀ V ∈ T.dim n, ∀ c : ℂ,
      (∀ j : A, sampleValue (F x) j.val (V,c) = 0) → V = 0 := by
    rw [ae_all_iff]
    intro n
    obtain ⟨m,d,b,u,h⟩ := r n
    exact batch_pointwise i l a b u h
  filter_upwards [q] with x hx
  rw [finite_iff l]
  intro V c e
  obtain ⟨n,p⟩ := l.dim_top V
  exact hx n V p c e

#print axioms SourcedLimits.batch_pointwise
#print axioms SourcedLimits.batch_sufficient
end SourcedLimits
