import Mathlib

/-! Select actual probes, with no linear combinations of measurement
rows. The columns can be chosen dual on a complement of the free null
space. This includes the case of zero free rank. -/
noncomputable section
open Module Set
namespace PhysicalSector

theorem probe_basis {E J : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (N : Submodule ℂ E) (L : J → E →ₗ[ℂ] ℂ)
    (separates : ∀ V, (∀ j, L j V = 0) → V ∈ N) :
    ∃ (d : ℕ) (row : Fin d → J) (col : Fin d → E),
      finrank ℂ E = d + finrank ℂ N ∧
      ∀ i j, L (row i) (col j) = (1 : Matrix (Fin d) (Fin d) ℂ) i j := by
  classical
  obtain ⟨C, hC⟩ := N.exists_isCompl
  let l : J → Dual ℂ C := fun i => (L i).comp C.subtype
  have top : Submodule.span ℂ (range l) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro V ne
    by_contra! h
    have k := separates V fun i => h _ ⟨i, rfl⟩
    exact ne (Subtype.ext ((Submodule.disjoint_def.mp hC.disjoint) _ k V.property))
  obtain ⟨f, hf, spans, lin⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (range l)
  choose row e using hf
  let b := Basis.mk lin (le_of_eq (spans.trans top).symm)
  refine ⟨_, row, fun j => ((evalEquiv ℂ C).symm (b.dualBasis j) : C).val, ?_, ?_⟩
  · rw [top, finrank_top, Subspace.dual_finrank_eq, add_comm, Submodule.finrank_add_eq_of_isCompl hC]
  intro i j
  have eq : l (row i) = b i := (e i).trans (Basis.mk_apply _ _ _).symm
  change l (row i) ((evalEquiv ℂ C).symm (b.dualBasis j)) = _
  rw [eq, apply_evalEquiv_symm_apply, Basis.dualBasis_apply_self, Matrix.one_apply]

#print axioms PhysicalSector.probe_basis
end PhysicalSector
