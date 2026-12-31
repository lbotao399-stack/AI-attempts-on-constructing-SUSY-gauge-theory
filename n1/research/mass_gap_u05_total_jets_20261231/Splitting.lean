import TotalJets.Columns

/-! # Independent columns preserving parity and reflections -/

noncomputable section
namespace TotalJets
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Symmetry
open scoped ContDiff
variable {n : ℕ} {P Q : Raw} {μ ν : Fin 4}
open GoT hiding eps
open LatticeDag LatticeDag.OneMap DerivativeFields
variable {tr : Trajectory} {R : Renormalization tr} {F : Fam} {γ : List (Fin 4)}
variable {V W : Label} {i N : ℕ}

/-! The derivative subspace is stable under fermion parity and all four reflections. -/

variable {m k : ℕ} {T A : Label →ₗ[ℂ] Fam}
variable {U : Current}


def parVec (U : Current) : Current := fun μ => lpar (U μ)

def reflVec (a : Fin 4) (U : Current) : Current :=
  fun μ => eps μ a • lrefl a (U μ)

theorem divD_par (U : Current) : divD (parVec U) = lpar (divD U) := by
  rw [divD_apply, divD_apply, map_sum]
  exact Finset.sum_congr rfl fun μ _ => (D_axial μ).2 _

theorem divD_refl (a : Fin 4) (U : Current) :
    divD (reflVec a U) = lrefl a (divD U) := by
  rw [divD_apply, divD_apply, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [reflVec, map_smul, (D_axial μ).1, smul_smul, eps_sq, one_smul]

theorem cover_par (h : W ∈ cover n) : lpar W ∈ cover n := by
  obtain ⟨V,hV,U,hU,rfl⟩ := in_cover.mp h
  refine in_cover.mpr ⟨_,lpar_dim hV,parVec U,?_,?_⟩
  · exact mem_vec.mpr fun μ => lpar_dim (mem_vec.mp hU μ)
  rw [divD_par, map_add]

theorem cover_refl (a : Fin 4) (h : W ∈ cover n) : lrefl a W ∈ cover n := by
  obtain ⟨V,hV,U,hU,rfl⟩ := in_cover.mp h
  refine in_cover.mpr ⟨_,lrefl_dim a hV,reflVec a U,?_,?_⟩
  · exact mem_vec.mpr fun μ => Submodule.smul_mem _ _ (lrefl_dim a (mem_vec.mp hU μ))
  rw [divD_refl, map_add]

/-! Project onto the old labels plus all first derivatives, preserving reflection laws. -/

variable {m k : ℕ} {T A : Label →ₗ[ℂ] Fam}
variable {U : Current}
variable {p : Module.End ℂ Label}


structure Split (n : ℕ) (p : Module.End ℂ Label) : Prop where
  onto : ∀ V, p V ∈ cover n
  fix : ∀ V ∈ cover n, p V = V
  refl : ∀ a V, p (lrefl a V) = lrefl a (p V)
  par : ∀ V, p (lpar V) = lpar (p V)

theorem exists_split (n : ℕ) : ∃ p, Split n p := by
  let g : Module.End ℂ Label → Prop :=
    fun t => (∀ V, t V ∈ cover n) ∧ ∀ V ∈ cover n, t V = V
  obtain ⟨u, hu⟩ := Submodule.exists_isCompl (cover n)
  have hp : ∀ M, g M → g (OneMap.mean labelOps.p labelOps.p M) := by
    rintro M ⟨h,h'⟩
    refine ⟨fun V => Submodule.smul_mem _ _ (add_mem (h V) (cover_par (h _))), ?_⟩
    intro V hV
    rw [mean_apply, h' V hV, h' _ (show labelOps.p V ∈ _ from cover_par hV),
      labelOps.pp, ← two_smul ℂ V, smul_smul]
    norm_num
  have hr : ∀ a M, g M → g (OneMap.mean (labelOps.r a) (labelOps.r a) M) := by
    rintro a M ⟨h,h'⟩
    refine ⟨fun V => Submodule.smul_mem _ _ (add_mem (h V) (cover_refl a (h _))), ?_⟩
    intro V hV
    rw [mean_apply, h' V hV, h' _ (show labelOps.r a V ∈ _ from cover_refl a hV),
      labelOps.rr, ← two_smul ℂ V, smul_smul]
    norm_num
  obtain ⟨p,⟨ha,hb⟩,hc,hd⟩ := exists_mean labelOps labelOps g hp hr
    ((cover n).subtype ∘ₗ Submodule.linearProjOfIsCompl _ u hu)
    ⟨fun _ => Subtype.property _, fun V hV =>
      congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hu ⟨V, hV⟩)⟩
  exact ⟨p,ha,hb,hc,hd⟩

theorem Split.old (h : Split n p) (hV : V ∈ Label.dim (n + 1)) : p V = V :=
  h.fix V (old_covered n hV)

theorem Split.part (h : Split n p) (hV : V ∈ Label.dim (n + 2)) :
    V - p V ∈ Label.dim (n + 2) ∧ p (V - p V) = 0 :=
  ⟨sub_mem hV (cover_le n (h.onto V)), by rw [map_sub, h.fix _ (h.onto V), sub_self]⟩

/-! The linear prescription on the covered part already intertwines the five symmetries. -/

variable {m k : ℕ} {T A : Label →ₗ[ℂ] Fam}
variable {U : Current}
variable {p : Module.End ℂ Label}


structure Sym (T : Label →ₗ[ℂ] Fam) : Prop where
  r : ∀ a V, T (lrefl a V) = frefl a (T V)
  p : ∀ V, T (lpar V) = fpar (T V)

theorem divS_par (h : Sym T) (U : Current) : divS T (parVec U) = fpar (divS T U) := by
  rw [divS_apply, divS_apply, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [parVec, h.p, S_par]

theorem divS_refl (h : Sym T) (a : Fin 4) (U : Current) :
    divS T (reflVec a U) = frefl a (divS T U) := by
  rw [divS_apply, divS_apply, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [reflVec, map_smul, h.r, map_smul, S_refl]

theorem Prescribes.par (g : Prescribes n T A) (h : Sym T) (hW : W ∈ cover n) :
    A (lpar W) = fpar (A W) := by
  obtain ⟨V,hV,U,hU,rfl⟩ := in_cover.mp hW
  have u : parVec U ∈ vec n := mem_vec.mpr fun μ => lpar_dim (mem_vec.mp hU μ)
  rw [g V hV U hU, map_add, ← divD_par, g _ (lpar_dim hV) _ u, h.p, divS_par h, map_add]

theorem Prescribes.refl (g : Prescribes n T A) (h : Sym T) (a : Fin 4) (hW : W ∈ cover n) :
    A (lrefl a W) = frefl a (A W) := by
  obtain ⟨V,hV,U,hU,rfl⟩ := in_cover.mp hW
  have u : reflVec a U ∈ vec n :=
    mem_vec.mpr fun μ => Submodule.smul_mem _ _ (lrefl_dim a (mem_vec.mp hU μ))
  rw [g V hV U hU, map_add, ← divD_refl, g _ (lrefl_dim a hV) _ u, h.r, divS_refl h, map_add]

#print axioms TotalJets.parVec
#print axioms TotalJets.reflVec
#print axioms TotalJets.divD_par
#print axioms TotalJets.divD_refl
#print axioms TotalJets.cover_par
#print axioms TotalJets.cover_refl
#print axioms TotalJets.Split
#print axioms TotalJets.exists_split
#print axioms TotalJets.Split.old
#print axioms TotalJets.Split.part
#print axioms TotalJets.Sym
#print axioms TotalJets.divS_par
#print axioms TotalJets.divS_refl
#print axioms TotalJets.Prescribes.par
#print axioms TotalJets.Prescribes.refl

end TotalJets
end
