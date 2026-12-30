import PairObserver.Volume
import VacuumRank.Diagonal

/-! The same complementary projection at both ends of every reading. -/
noncomputable section
namespace ParityRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset PairObserver
open scoped Matrix.L2OpNorm InnerProductSpace
variable {α ι : Type} [Fintype α] [Fintype ι]
open Module
variable [DecidableEq α] [DecidableEq ι]

def reject (S : Submodule ℂ (vec α)) : Matrix α α ℂ :=
  Matrix.toEuclideanLin.symm
    (LinearMap.id - S.subtype.comp S.orthogonalProjection.toLinearMap)

variable (S : Submodule ℂ (vec α))

omit [DecidableEq α] in
theorem join_cost (S T : Submodule ℂ (vec α)) :
    finrank ℂ ↥(S ⊔ T) ≤ finrank ℂ S + finrank ℂ T :=
  (Nat.le_add_right _ _).trans_eq (Submodule.finrank_sup_add_finrank_inf_eq S T)

theorem rejection (x : vec α) :
    act (reject S) x = x - S.orthogonalProjection x := by
  rw [act,reject,LinearEquiv.apply_symm_apply]
  rfl

theorem reject_zero (x : vec α) (h : x ∈ S) : act (reject S) x = 0 := by
  rw [rejection, Submodule.orthogonalProjection_eq_self_iff.mpr h, sub_self]

theorem reject_on {A : Matrix α ι ℂ}
    (h : LinearMap.range (Matrix.toEuclideanLin A) ≤ S) :
    reject S * A = 0 := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  change act (reject S * A) x = act 0 x
  rw [compose,act_zero]
  exact reject_zero S _ (h ⟨x,rfl⟩)

theorem reject_self : (reject S)ᴴ = reject S := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_conjTranspose_eq_adjoint]
  apply LinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [LinearMap.adjoint_inner_left]
  change ⟪x,act (reject S) y⟫_ℂ = ⟪act (reject S) x,y⟫_ℂ
  rw [rejection,rejection,inner_sub_right,inner_sub_left]
  have h := S.orthogonalProjection_inner_eq_zero x (S.orthogonalProjection y)
      (S.orthogonalProjection y).property
  rw [inner_sub_left, sub_eq_zero] at h
  rw [h]
  congr 1
  exact S.inner_orthogonalProjection_eq_of_mem_left (S.orthogonalProjection x) y

theorem reject_twice : reject S * reject S = reject S := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  change act (reject S * reject S) x = act (reject S) x
  rw [compose,rejection S x]
  have h := reject_zero S _ (S.orthogonalProjection x).property
  unfold act at *
  rw [map_sub,h,sub_zero]
  exact rejection S x

theorem reject_small : ‖reject S‖ ≤ 1 := by
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖act (reject S) x‖ ≤ _
  rw [one_mul,rejection]
  have he : ‖x‖ * ‖x‖ =
      ‖x-S.orthogonalProjection x‖ * ‖x-S.orthogonalProjection x‖ +
      ‖(S.orthogonalProjection x : vec α)‖ * ‖(S.orthogonalProjection x : vec α)‖ :=
    S.orthogonalProjectionFn_norm_sq x
  nlinarith [sq_nonneg ‖(S.orthogonalProjection x : vec α)‖,norm_nonneg x]

theorem reject_size : size (1-reject S) = finrank ℂ S := by
  rw [via_basis,← VacuumRank.budget S]
  apply sum_congr rfl
  intro i _
  rw [act_diff,unit_act,rejection,sub_sub_cancel,Submodule.norm_coe]

#print axioms ParityRank.reject
#print axioms ParityRank.join_cost
#print axioms ParityRank.rejection
#print axioms ParityRank.reject_zero
#print axioms ParityRank.reject_on
#print axioms ParityRank.reject_self
#print axioms ParityRank.reject_twice
#print axioms ParityRank.reject_small
#print axioms ParityRank.reject_size

end ParityRank
end
