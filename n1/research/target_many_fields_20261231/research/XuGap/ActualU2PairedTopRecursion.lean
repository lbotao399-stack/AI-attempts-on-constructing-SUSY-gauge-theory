import XuGap.ActualU2ExteriorCAR
namespace XuGap.ActualU2PairedTopRecursion
noncomputable section
open CliffordAlgebra ActualU2ExteriorCAR
variable {V:Type*} [AddCommGroup V] [Module ℂ V]
local notation "E" => ExteriorAlgebra ℂ V
def pairWedge (L:List (V×V)):E :=
    (L.map (fun p=>ExteriorAlgebra.ι ℂ p.1 * ExteriorAlgebra.ι ℂ p.2)).prod
theorem pairWedge_nil : pairWedge ([]:List (V×V))=1:=rfl
theorem pairWedge_cons (v:V×V) (L:List (V×V)) :
    pairWedge (v::L)=creation v.1 (creation v.2 (pairWedge L)) := by
  simp [pairWedge,creation_apply,mul_assoc]
theorem ann_pairWedge_zero (d:Module.Dual ℂ V) (L:List (V×V))
    (h:∀ v∈L,d v.1=0 ∧ d v.2=0):
    annihilation d (pairWedge L)=0 := by
  induction L with
  | nil => rw [pairWedge_nil,annihilation_apply,contractLeft_one]
  | cons v L ih =>
    have h1:=h v (List.mem_cons_self)
    have h2:=ih (fun w hw=>h w (List.mem_cons_of_mem _ hw))
    rw [pairWedge_cons,creation_apply,creation_apply,annihilation_apply,contractLeft_ι_mul,h1.1,contractLeft_ι_mul,h1.2]
    change 0 • _-ExteriorAlgebra.ι ℂ v.1*(0 • pairWedge L-ExteriorAlgebra.ι ℂ v.2*annihilation d (pairWedge L))=0
    rw [h2,zero_smul,zero_smul,mul_zero,sub_zero,mul_zero,sub_zero]
variable (T:ExteriorAlgebra ℂ V→ₗ[ℂ]ℂ) (d:V→ₗ[ℂ]Module.Dual ℂ V)
variable (hT:∀ (u:V) (x:ExteriorAlgebra ℂ V),T (creation u x)= -(T (annihilation (d u) x)))
include hT in
theorem paired_top_recursion (L:List (V×V))
    (hpair:∀ v∈L,d v.1 v.2= -1)
    (hcross:L.Pairwise fun u v=>d u.1 v.1=0 ∧ d u.1 v.2=0):
    T (pairWedge L)=T 1 := by
  induction L with
  | nil => rw [pairWedge_nil]
  | cons v L ih =>
    have hp:=hpair v List.mem_cons_self
    have hc:=List.pairwise_cons.mp hcross
    have hz:=ann_pairWedge_zero (d v.1) L hc.1
    rw [pairWedge_cons,hT,creation_apply,annihilation_apply,contractLeft_ι_mul,hp]
    change -(T ((-1:ℂ) • pairWedge L-ExteriorAlgebra.ι ℂ v.2*annihilation (d v.1) (pairWedge L)))=_
    rw [hz,mul_zero,sub_zero,map_smul,neg_one_smul,neg_neg,ih (fun w hw=>hpair w (List.mem_cons_of_mem _ hw)) hc.2]
#print axioms pairWedge_cons
#print axioms ann_pairWedge_zero
#print axioms paired_top_recursion
end
end XuGap.ActualU2PairedTopRecursion
