import XuGap.ActualU2BerezinAnnihilation
import XuGap.ActualU2PairParticleHole
namespace XuGap.ActualU2ReferenceBra
noncomputable section
open CliffordAlgebra ActualU2ExteriorBerezin ActualU2ExteriorCAR ActualU2BerezinAnnihilation ActualU2PairParticleHole
variable {V:Type*} [AddCommGroup V] [Module ℂ V]
theorem exterior_contraction_natural (N:ℕ) (P:V→ₗ[ℂ]Vec N)
    (d:Module.Dual ℂ (Vec N)) (x:ExteriorAlgebra ℂ V) :
    ExteriorAlgebra.map P (annihilation (d.comp P) x)=annihilation d (ExteriorAlgebra.map P x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap c =>
    simp only [annihilation_apply,contractLeft_algebraMap,map_zero,(ExteriorAlgebra.map P).commutes]
  | add x y hx hy =>
    simp only [map_add,hx,hy]
  | ι_mul x u hx =>
    simp only [annihilation_apply,contractLeft_ι_mul,map_sub,map_smul,map_mul,
      ExteriorAlgebra.map_apply_ι,LinearMap.comp_apply]
    simp only [annihilation_apply] at hx
    rw [hx]
def referenceBra (N:ℕ) (P:V→ₗ[ℂ]Vec N) : ExteriorAlgebra ℂ V→ₗ[ℂ]ℂ :=
    (berezin N).comp (ExteriorAlgebra.map P).toLinearMap
theorem refBra_kill_ann (N:ℕ) (P:V→ₗ[ℂ]Vec N) (d:Module.Dual ℂ (Vec N)) (x:ExteriorAlgebra ℂ V) :
    referenceBra N P (annihilation (d.comp P) x)=0 := by
  change berezin N (ExteriorAlgebra.map P (annihilation (d.comp P) x))=0
  rw [exterior_contraction_natural]
  exact berezin_annihilation_zero N d _
theorem refBra_kill_create (N:ℕ) (P:V→ₗ[ℂ]Vec N) (v:V) (h:P v=0) (x:ExteriorAlgebra ℂ V) :
    referenceBra N P (creation v x)=0 := by
  change berezin N (ExteriorAlgebra.map P (ExteriorAlgebra.ι ℂ v*x))=0
  rw [map_mul,ExteriorAlgebra.map_apply_ι,h,map_zero,zero_mul,map_zero]

variable {p K:ℕ} (plus:Fin p→Bool)
abbrev PlusSlot (plus:Fin p→Bool):={i:PairSlot p//plus i.1=true}
def plusRestriction (e:Fin K≃PlusSlot plus):PVec p→ₗ[ℂ]Vec K where
  toFun v j:=v (e j).val
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
theorem actual_refBra_y_zero (e:Fin K≃PlusSlot plus) (i:PairSlot p) (x:PFock p) :
    referenceBra K (plusRestriction plus e) (yOp plus i x)=0 := by
  unfold yOp
  by_cases h:plus i.1=true
  · simp only [h,if_true,LinearMap.smul_apply,map_smul]
    have hp : plus (partner i).1=true := h
    let j:=e.symm ⟨partner i,hp⟩
    have he : LinearMap.proj (partner i) = (LinearMap.proj j).comp (plusRestriction plus e) := by
      apply LinearMap.ext
      intro v
      change v (partner i)=v (e j).val
      rw [show e j=⟨partner i,hp⟩ from e.apply_symm_apply _]
    unfold aOp
    rw [he,refBra_kill_ann,smul_zero]
  · simp only [h,Bool.false_eq_true,if_false]
    unfold cOp
    apply refBra_kill_create
    funext j
    change basisVec i (e j).val=0
    have hn:(e j).val≠i := by
      intro he
      have hh:plus (e j).val.1=true := (e j).property
      rw [he] at hh
      exact h hh
    simp [basisVec,Pi.single_apply,hn]
#print axioms exterior_contraction_natural
#print axioms refBra_kill_ann
#print axioms refBra_kill_create
#print axioms actual_refBra_y_zero
end
end XuGap.ActualU2ReferenceBra
