import BareOrder

/-!
# Canonical adjacent frames in every invariant subspace
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
variable {m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {b l r : List (Fields n)}

def Bare.space (a : Bare n m) := span ℂ (Set.range a.v)

structure Roster (P : Submodule ℂ (Fields n)) (m : ℕ) extends Bare n m where
  orth : Orthonormal ℂ v
  full : toBare.space = P

theorem roster_exists (P : Submodule ℂ (Fields n))
    (h : ∀ u ∈ P, gridJ physicalJ u ∈ P) :
    ∃ m, Nonempty (Roster P m) := by
  obtain ⟨m,_,⟨T⟩⟩ := fields_basis P h
  let e := (adjacent m).symm.trans (lineOrder m)
  refine ⟨m,⟨⟨⟨T.v ∘ e,?_⟩,T.orth.comp _ e.injective,?_⟩⟩⟩
  · intro i
    simp only [Function.comp_apply,e,Equiv.trans_apply,Equiv.symm_apply_apply,T.paired]
  · change span ℂ (Set.range (T.v ∘ e)) = P
    rw [Set.range_comp,Equiv.range_eq_univ,Set.image_univ,T.full]

theorem roster_size (a : Roster P m) : finrank ℂ P = 2*m := by
  rw [←a.full,Bare.space,finrank_span_eq_card a.orth.linearIndependent,Fintype.card_fin]

theorem roster_norm (a : Roster P m) : ‖a.ket‖ = 1 := by
  apply filled_norm
  · intro t ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    exact a.orth.1 i
  · exact List.pairwise_ofFn.mpr fun i j e => a.orth.2 e.ne

theorem roster_unit (a b : Roster P m) :
    b.ket = ⟪a.ket,b.ket⟫_ℂ • a.ket := by
  let T := Fintype.linearCombination ℂ a.v
  have r : LinearMap.range T = P := by rw [Fintype.range_linearCombination];exact a.full
  have e (j : Fin (2*m)) : b.v j ∈ LinearMap.range T := by
    rw [r.trans b.full.symm]
    exact subset_span (Set.mem_range_self j)
  choose z hz using (show ∀ j, ∃ v, T v = b.v j from e)
  let D : Matrix (Fin (2*m)) (Fin (2*m)) ℂ := fun i j => z j i
  have g : b.ket = D.det • a.ket := by
    have u := slater_det T D
    have h : columns T = List.ofFn a.v := by
      simp [columns,T,Fintype.linearCombination_apply_single]
    rw [h] at u
    change filled (List.ofFn fun j => T (z j)) = _ at u
    simp only [hz] at u
    exact u
  rw [g,inner_smul_right,inner_self_eq_norm_sq_to_K,roster_norm]
  simp

theorem roster_unique (a : Roster P m) (b : Roster P k) : b.ket = a.ket := by
  have e : m=k := by have q := (roster_size a).symm.trans (roster_size b); omega
  subst k
  have q := roster_unit a b
  have t := congrArg norm q
  rw [norm_smul,roster_norm,roster_norm,mul_one] at t
  rw [bare_sign _ _ a.orth,←t,Complex.ofReal_one,one_smul] at q
  exact q

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.roster_exists
#print axioms XuGap.MagneticGrid.roster_size
#print axioms XuGap.MagneticGrid.roster_norm
#print axioms XuGap.MagneticGrid.roster_unit
#print axioms XuGap.MagneticGrid.roster_unique
