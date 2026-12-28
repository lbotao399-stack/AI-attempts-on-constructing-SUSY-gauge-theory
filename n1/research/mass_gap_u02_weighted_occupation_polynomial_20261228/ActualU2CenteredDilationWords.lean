import XuGap.ActualU2ActualParticleHoleWick
import Mathlib.Tactic.NoncommRing
namespace XuGap.ActualU2CenteredDilationWords
noncomputable section
open CliffordAlgebra ActualU2PairParticleHole ActualU2LinearParticleHole ActualU2FieldExteriorRepresentation ActualU2ActualParticleHoleWick
open scoped BigOperators
variable {p:ℕ} (plus:Fin p→Bool)
def orderedXWord (L:List (PVec p)):PEnd p:=(L.map (xLinear plus)).prod
theorem centered_x_anti_apply (u v:PVec p) (z:PFock p):
    xLinear plus u (xLinear plus v z)= -(xLinear plus v (xLinear plus u z)) := by
  have h:=xx_linear_anti plus u v
  have hh:=congrArg (fun F:PEnd p=>F z) h
  change xLinear plus u (xLinear plus v z)+xLinear plus v (xLinear plus u z)=0 at hh
  exact eq_neg_of_add_eq_zero_left hh
theorem centered_kill_through_word (u:PVec p) (L:List (PVec p)) (z:PFock p)
    (h:xLinear plus u z=0):
    xLinear plus u (orderedXWord plus L z)=0 := by
  induction L with
  | nil => simpa [orderedXWord] using h
  | cons v L ih =>
    change xLinear plus u (xLinear plus v (orderedXWord plus L z))=0
    rw [centered_x_anti_apply,ih,map_zero,neg_zero]
theorem centered_dilation_word (L:List (PVec p×PVec p)) (z:PFock p) (a:ℂ)
    (h:∀ v∈L,xLinear plus v.2 z=0):
    orderedXWord plus (L.map (fun v=>a • v.1+v.2)) z=
      a^L.length • (orderedXWord plus (L.map Prod.fst) z) := by
  induction L with
  | nil => simp [orderedXWord]
  | cons v L ih =>
    have htail:=ih (fun w hw=>h w (List.mem_cons_of_mem _ hw))
    have hv:=h v List.mem_cons_self
    change xLinear plus (a • v.1+v.2) (orderedXWord plus (L.map (fun v=>a • v.1+v.2)) z)=
      a^(L.length+1) • xLinear plus v.1 (orderedXWord plus (L.map Prod.fst) z)
    rw [htail,map_add,LinearMap.add_apply]
    simp only [map_smul,LinearMap.smul_apply]
    rw [centered_kill_through_word plus v.2 (L.map Prod.fst) z hv,smul_zero,add_zero,smul_smul,pow_succ]
#print axioms centered_x_anti_apply
#print axioms centered_kill_through_word
#print axioms centered_dilation_word
end
end XuGap.ActualU2CenteredDilationWords
