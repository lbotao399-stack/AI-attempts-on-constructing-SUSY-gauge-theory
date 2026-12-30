import DtrSum

/-!
# Measurable windows for a countable menu of approximate inverses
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

theorem from_cover (a : EventTable C r) {m : ℕ} {b : Fin m → T.L × ℂ} {z : Fin m → ℂ}
    {k : ℕ} {I : Type} [Countable I] (s : I → Finset A) (c : ∀ i, ↥(s i) → ℂ)
    (p : ∀ᵐ x ∂C.μ, ∃ i, ∀ j, ‖decode (C := C) (s i) (c i) r x (b j) - z j‖ < tolerance k) :
    LocalTests C A b z k := by
  letI := C.prob
  let f (i : I) (j : Fin m) (x : C.Λ) := decode (C := C) (s i) (c i) r x (b j) - z j
  have h (i : I) (j : Fin m) : AEMeasurable (f i j) C.μ :=
    (local_formula a (s i) (c i) (b j) (z j)).1.aemeasurable
  let g (i : I) (j : Fin m) := (h i j).mk (f i j)
  let E (i : I) := {x | ∀ j, ‖g i j x‖ < tolerance k}
  have hm (i : I) : MeasurableSet (E i) := by
    simp only [E,setOf_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt (h i j).measurable_mk.norm measurable_const
  have eq : ∀ᵐ x ∂C.μ, ∀ i j, f i j x = g i j x :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => (h i j).ae_eq_mk
  refine ⟨I,inferInstance,E,s,c,hm,?_,?_⟩
  · filter_upwards [p,eq] with x hx e
    obtain ⟨i,hi⟩ := hx
    exact ⟨i,fun j => by rw [← e i j]; exact hi j⟩
  intro i D d u j
  rw [← (local_formula a (s i) (c i) (b j) (z j)).2 D d,mul_comm]
  apply norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top _ _)
  filter_upwards [ae_restrict_of_ae eq,ae_restrict_mem d] with x hx hD
  change ‖f i j x‖ ≤ tolerance k
  rw [hx i j]
  exact (u hD j).le

#print axioms SourcedLimits.from_cover
end SourcedLimits
