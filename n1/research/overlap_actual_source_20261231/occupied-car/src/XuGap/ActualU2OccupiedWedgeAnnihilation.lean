import XuGap.ActualU2PairedTopRecursion
import Mathlib.Tactic.NoncommRing
namespace XuGap.ActualU2OccupiedWedgeAnnihilation
noncomputable section
open CliffordAlgebra ActualU2ExteriorCAR ActualU2PairedTopRecursion
variable {V:Type*} [AddCommGroup V] [Module ℂ V]
local notation "E" => ExteriorAlgebra ℂ V
def vectorWedge (L:List V):E := (L.map (ExteriorAlgebra.ι ℂ)).prod
def flatPairs (L:List (V×V)):List V:=L.flatMap (fun p=>[p.1,p.2])
theorem pairWedge_flat (L:List (V×V)):pairWedge L=vectorWedge (flatPairs L) := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    simp [pairWedge,vectorWedge,flatPairs,List.flatMap_cons,List.map_append,List.prod_append,mul_assoc] at *
    rw [ih]
theorem creation_vector_mem_zero (L:List V) (v:V) (h:v∈L):
    creation v (vectorWedge L)=0 := by
  induction L with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons u L ih =>
    change creation v ((ExteriorAlgebra.ι ℂ u)*vectorWedge L)=0
    rw [creation_apply,←mul_assoc]
    rcases List.mem_cons.mp h with he|hm
    · subst u
      rw [ExteriorAlgebra.ι_sq_zero,zero_mul]
    · have hanti : ExteriorAlgebra.ι ℂ v*ExteriorAlgebra.ι ℂ u= -(ExteriorAlgebra.ι ℂ u*ExteriorAlgebra.ι ℂ v) :=
        eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
      rw [hanti,neg_mul,mul_assoc]
      have hh:=ih hm
      rw [creation_apply] at hh
      rw [hh,mul_zero,neg_zero]
theorem creation_span_zero (L:List V) (v:V) (h:v∈Submodule.span ℂ {u:V|u∈L}):
    creation v (vectorWedge L)=0 := by
  induction h using Submodule.span_induction with
  | mem v hv => exact creation_vector_mem_zero L v hv
  | zero => simp [creation_apply]
  | add u v _ _ hu hv =>
    simp only [creation_apply,map_add,add_mul] at *
    rw [hu,hv,add_zero]
  | smul c v _ hv =>
    simp only [creation_apply,map_smul,smul_mul_assoc] at *
    rw [hv,smul_zero]
theorem occupied_pair_creation_zero (L:List (V×V)) (P:V→ₗ[ℂ]V)
    (h:∀ v,P v∈Submodule.span ℂ {u:V|u∈flatPairs L}) (v:V):
    creation (P v) (pairWedge L)=0 := by
  rw [pairWedge_flat]
  exact creation_span_zero (flatPairs L) (P v) (h v)
theorem occupied_pair_annihilation_zero (L:List (V×V)) (d:V→ₗ[ℂ]Module.Dual ℂ V)
    (h:∀ v,∀ u∈L,d v u.1=0 ∧ d v u.2=0) (v:V):
    annihilation (d v) (pairWedge L)=0 :=
  ann_pairWedge_zero (d v) L (h v)
#print axioms pairWedge_flat
#print axioms creation_vector_mem_zero
#print axioms creation_span_zero
#print axioms occupied_pair_creation_zero
#print axioms occupied_pair_annihilation_zero
end
end XuGap.ActualU2OccupiedWedgeAnnihilation
