import JtRank

/-!
# From separating linear jets to the field-equation inequality on a reconstructed mixture
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

def JetSurjection (n : ℕ) : Prop :=
  ∃ f : polyDim n →ₗ[ℂ] Alg, Low n ≤ LinearMap.range f ∧ symbolNull n ≤ LinearMap.ker f

theorem free_lower (n : ℕ) (h : JetSurjection n) :
    freeM.d n + finrank ℂ ↥(freeNull ⊓ Label.dim n) ≤ finrank ℂ (Label.dim n) := by
  obtain ⟨f,p,q⟩ := h
  have a := Submodule.finrank_mono p
  have b := Submodule.finrank_mono q
  have c := f.finrank_range_add_finrank_ker
  have d := (symbolNull n).finrank_quotient_add_finrank
  have e := tangent_bound n
  change finrank ℂ (Low n) + _ ≤ _
  omega

theorem quotient_injection {V H : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H] (N : Submodule ℂ V)
    (h : finrank ℂ H + finrank ℂ N ≤ finrank ℂ V) :
    ∃ F : H →ₗ[ℂ] V, ∀ u, F u ∈ N → u = 0 := by
  have l : finrank ℂ H ≤ finrank ℂ (V ⧸ N) :=
    Nat.le_of_add_le_add_right (h.trans_eq N.finrank_quotient_add_finrank.symm)
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank l
  let b := finBasis ℂ H
  let A := b.constr ℂ v
  obtain ⟨G,r⟩ := N.mkQ.exists_rightInverse_of_surjective N.range_mkQ
  refine ⟨G.comp A,fun u hu => ?_⟩
  have z : G (A u) ∈ LinearMap.ker N.mkQ := by rw [Submodule.ker_mkQ]; exact hu
  rw [LinearMap.mem_ker,← LinearMap.comp_apply,r,LinearMap.id_apply] at z
  have t := congrArg A (b.sum_repr u)
  simp only [map_sum,map_smul,show ∀ i, A (b i) = v i from fun i => b.constr_basis ℂ v i,z] at t
  have c := Fintype.linearIndependent_iff.mp hv _ t
  exact b.repr.injective (by ext i; rw [c]; simp)

theorem free_independent (h : ∀ n, JetSurjection n) : FreeIndependent := by
  intro n
  apply quotient_injection (freeNull.comap (Label.dim n).subtype)
  simpa only [Free.X,finrank_euclideanSpace_fin,finrank_comap_subtype] using free_lower n (h n)

theorem from_linear_jets (h : ∀ n, JetSurjection n)
    {P : Programme} {E : Euclid P} (l : LatticeFacts P E) (c : Chosen P E)
    (z : P.VacuumEnergyZero) (f : ShortDistanceFrame freeM P) : FieldEquations P E := by
  intro s n
  have a := free_lower n (h n)
  rw [← fixed_sizes l c z f s n] at a
  exact Nat.le_of_add_le_add_left a

#print axioms LinearJets.JetSurjection
#print axioms LinearJets.free_lower
#print axioms LinearJets.quotient_injection
#print axioms LinearJets.free_independent
#print axioms LinearJets.from_linear_jets
end LinearJets
