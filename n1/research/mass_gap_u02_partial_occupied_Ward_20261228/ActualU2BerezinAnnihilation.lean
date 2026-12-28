import XuGap.ActualU2ExteriorCAR
import Mathlib.LinearAlgebra.Dimension.Finite
namespace XuGap.ActualU2BerezinAnnihilation
noncomputable section
open CliffordAlgebra ExteriorAlgebra ActualU2ExteriorBerezin ActualU2ExteriorCAR
abbrev Vec (N:ℕ):=Fin N→ℂ
def exteriorDegree (N d:ℕ):Submodule ℂ (Ext N) :=
  Submodule.span ℂ (Set.range (ExteriorAlgebra.ιMulti ℂ d))
theorem creation_degree (N d:ℕ) (u:Vec N) (x:Ext N) (h:x∈exteriorDegree N d) :
    creation u x∈exteriorDegree N (d+1) := by
  unfold exteriorDegree at *
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v,rfl⟩:=hx
    apply Submodule.subset_span
    refine ⟨Fin.cons u v,?_⟩
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    simp [creation_apply,Matrix.vecTail,Function.comp_def]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
theorem contraction_degree (N d:ℕ) (l:Module.Dual ℂ (Vec N)) (v:Fin (d+1)→Vec N) :
    annihilation l (ExteriorAlgebra.ιMulti ℂ (d+1) v)∈exteriorDegree N d := by
  induction d with
  | zero =>
    rw [ExteriorAlgebra.ιMulti_succ_apply,ExteriorAlgebra.ιMulti_zero_apply,mul_one,annihilation_apply,contractLeft_ι]
    rw [Algebra.algebraMap_eq_smul_one]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨fun i=>Fin.elim0 i,by simp⟩
  | succ d ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply,annihilation_apply,contractLeft_ι_mul]
    apply Submodule.sub_mem
    · apply Submodule.smul_mem
      exact Submodule.subset_span ⟨Matrix.vecTail v,rfl⟩
    · change creation (v 0) (annihilation l (ExteriorAlgebra.ιMulti ℂ (d+1) (Matrix.vecTail v)))∈_
      exact creation_degree N d _ _ (ih _)
theorem berezin_degree_zero (N d:ℕ) (h:d≠N) (x:Ext N) (hx:x∈exteriorDegree N d) : berezin N x=0 := by
  unfold exteriorDegree at hx
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨v,rfl⟩:=hx; exact berezin_other_degree N d h v
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add,hx,hy,add_zero]
  | smul c x _ hx => rw [map_smul,hx,smul_zero]
theorem exterior_above_dimension_zero (N d:ℕ) (h:N<d) (v:Fin d→Vec N) :
    ExteriorAlgebra.ιMulti ℂ d v=0 := by
  apply AlternatingMap.map_linearDependent
  intro hl
  have hh:=hl.fintype_card_le_finrank
  simp [Module.finrank_fintype_fun_eq_card] at hh
  omega
theorem berezin_annihilation_zero (N:ℕ) (l:Module.Dual ℂ (Vec N)) (x:Ext N) :
    berezin N (annihilation l x)=0 := by
  have he : (berezin N).comp (annihilation l)=0 := by
    apply ExteriorAlgebra.lhom_ext
    intro d
    apply AlternatingMap.ext
    intro v
    change berezin N (annihilation l (ExteriorAlgebra.ιMulti ℂ d v))=0
    cases d with
    | zero => rw [ExteriorAlgebra.ιMulti_zero_apply,annihilation_apply,contractLeft_one,map_zero]
    | succ d =>
      by_cases h:d=N
      · rw [exterior_above_dimension_zero N (d+1) (by omega),map_zero,map_zero]
      · exact berezin_degree_zero N d h _ (contraction_degree N d l v)
  exact congrArg (fun F:Ext N→ₗ[ℂ]ℂ=>F x) he
#print axioms creation_degree
#print axioms contraction_degree
#print axioms berezin_degree_zero
#print axioms exterior_above_dimension_zero
#print axioms berezin_annihilation_zero
end
end XuGap.ActualU2BerezinAnnihilation
