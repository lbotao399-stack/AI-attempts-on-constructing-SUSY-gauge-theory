import WeightTurn.Section

/-! Averaging one section through parity and the four real structures preserves both its class and its finite gauge invariant range. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace WeightTurn

open LatticeDag.OneMap

def rawOps : Ops Raw :=
  ⟨Symmetry.refl,par.toLinearMap,refl_refl,par_par,refl_par,fun _ _ h P => refl_comm h P⟩

theorem Section.half {M N : Label →ₗ[ℂ] Raw} (p : Section M) (q : Section N) :
    Section ((1 / 2 : ℂ) • (M + N)) := by
  intro V
  refine ⟨?_,Submodule.smul_mem polynomials _ (add_mem (p V).2 (q V).2)⟩
  change V.val = classicalZero.mkQ ((1 / 2 : ℂ) • (M V + N V))
  rw [map_smul,map_add,← (p V).1,← (q V).1,← two_smul ℂ V.val,smul_smul]
  norm_num

theorem Section.parity {M : Label →ₗ[ℂ] Raw} (p : Section M) :
    Section (OneMap.conj labelOps.p rawOps.p M) := by
  intro V
  obtain ⟨n,h⟩ := finite_poly (p (lpar V)).2
  exact ⟨(congrArg Subtype.val (lpar_lpar V).symm).trans
    (lpar_mk _ _ (p (lpar V)).1),Submodule.mem_iSup_of_mem n (par_dim h)⟩

theorem Section.reflect {M : Label →ₗ[ℂ] Raw} (p : Section M) (a : Fin 4) :
    Section (OneMap.conj (labelOps.r a) (rawOps.r a) M) := by
  intro V
  obtain ⟨n,h⟩ := finite_poly (p (lrefl a V)).2
  exact ⟨(congrArg Subtype.val (lrefl_lrefl a V).symm).trans
    (lrefl_mk a _ _ (p (lrefl a V)).1),Submodule.mem_iSup_of_mem n (refl_dim a h)⟩

theorem reflected : ∃ J, Section J ∧
    (∀ a V, J (lrefl a V) = Symmetry.refl a (J V)) ∧ ∀ V, J (lpar V) = par (J V) := by
  obtain ⟨M,h⟩ := choose_section
  exact exists_mean labelOps rawOps Section (fun _ p => p.half p.parity)
    (fun a _ p => p.half (p.reflect a)) M h

end WeightTurn

#print axioms WeightTurn.Section.half
#print axioms WeightTurn.Section.parity
#print axioms WeightTurn.Section.reflect
#print axioms WeightTurn.reflected
