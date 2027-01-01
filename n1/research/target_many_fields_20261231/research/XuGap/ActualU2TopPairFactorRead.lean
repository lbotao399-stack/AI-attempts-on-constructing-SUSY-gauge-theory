import XuGap.ActualU2PairedTopRecursion
import XuGap.ActualU2BerezinAnnihilation
namespace XuGap.ActualU2TopPairFactorRead
noncomputable section
open ActualU2PairedTopRecursion ActualU2BerezinAnnihilation ActualU2ExteriorBerezin ActualU2ExteriorCAR
variable {N:ℕ}
def factorProduct (L:List (Vec N×Vec N)):Ext N :=
    (L.map (fun v=>1-ExteriorAlgebra.ι ℂ v.1*ExteriorAlgebra.ι ℂ v.2)).prod
theorem pairWedge_degree (L:List (Vec N×Vec N)):pairWedge L∈exteriorDegree N (2*L.length) := by
  induction L with
  | nil =>
    rw [pairWedge_nil,List.length_nil,mul_zero]
    apply Submodule.subset_span
    exact ⟨fun i=>Fin.elim0 i,by simp⟩
  | cons v L ih =>
    rw [pairWedge_cons,List.length_cons,mul_add]
    exact creation_degree N _ _ _ (creation_degree N _ _ _ ih)
theorem prefix_degree (k d:ℕ) (f:Fin k→Vec N) (x:Ext N) (hx:x∈exteriorDegree N d):
    ExteriorAlgebra.ιMulti ℂ k f*x∈exteriorDegree N (d+k) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply,mul_assoc]
    exact creation_degree N _ _ _ (ih _)
theorem prefix_pairWedge_low (k:ℕ) (f:Fin k→Vec N) (L:List (Vec N×Vec N))
    (h:k+2*L.length<N):
    berezin N (ExteriorAlgebra.ιMulti ℂ k f*pairWedge L)=0 :=
  berezin_degree_zero N _ (by omega) _ (prefix_degree k _ f _ (pairWedge_degree L))
theorem top_factor_read (L:List (Vec N×Vec N)) (k:ℕ) (f:Fin k→Vec N)
    (h:k+2*L.length≤N):
    berezin N (ExteriorAlgebra.ιMulti ℂ k f*factorProduct L)=
      (-1:ℂ)^L.length*berezin N (ExteriorAlgebra.ιMulti ℂ k f*pairWedge L) := by
  induction L generalizing k f with
  | nil => simp [factorProduct,pairWedge]
  | cons v L ih =>
    have hlow:k+2*L.length<N := by simp at h; omega
    let P:=ExteriorAlgebra.ιMulti ℂ k f
    let F:=factorProduct L
    let u:=ExteriorAlgebra.ι ℂ v.1
    let w:=ExteriorAlgebra.ι ℂ v.2
    have hs : factorProduct (v::L)=(1-u*w)*F:=rfl
    have hg : pairWedge (v::L)=u*w*pairWedge L := by simp [pairWedge,u,w,mul_assoc]
    rw [hs,hg,mul_assoc,sub_mul,one_mul,mul_sub,map_sub,←mul_assoc P]
    have h0:=ih k f hlow.le
    rw [prefix_pairWedge_low k f L hlow,mul_zero] at h0
    have hv : ExteriorAlgebra.ιMulti ℂ (k+2) (Fin.append f ![v.1,v.2])=P*(u*w) := by
      rw [exterior_concat,ExteriorAlgebra.ιMulti_succ_apply]
      simp [Matrix.vecTail,P,u,w,ExteriorAlgebra.ιMulti_succ_apply]
    have h1:=ih (k+2) (Fin.append f ![v.1,v.2]) (by simp at h; omega)
    rw [hv] at h1
    rw [h0,h1,zero_sub,List.length_cons,pow_succ]
    simp [mul_assoc,P]
#print axioms pairWedge_degree
#print axioms prefix_degree
#print axioms prefix_pairWedge_low
#print axioms top_factor_read
end
end XuGap.ActualU2TopPairFactorRead
