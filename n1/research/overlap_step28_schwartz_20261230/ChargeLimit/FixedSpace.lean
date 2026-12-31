import ChargeLimit.Translations

/-! Projection onto the invariant subspace. No uniqueness of the invariant
vector and no spectral condition are assumed. -/
noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit.Spectral.Rep

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (R : Rep H)

def fixedSpace : Submodule ℂ H where
  carrier := {x | ∀ a, R.U a x = x}
  zero_mem' _ := map_zero _
  add_mem' hx hy a := by rw [map_add,hx a,hy a]
  smul_mem' t _ hx a := by rw [map_smul,hx a]

lemma fixed_mem (x : R.fixedSpace) (a : X) : R.U a x = x := x.property a

lemma fixed_closed : IsClosed (R.fixedSpace : Set H) := by
  change IsClosed {x | ∀ a, R.U a x = x}
  rw [Set.setOf_forall]
  exact isClosed_iInter fun a => isClosed_eq (R.U a).continuous continuous_id

variable [CompleteSpace H]

instance fixed_complete : CompleteSpace R.fixedSpace := R.fixed_closed.completeSpace_coe

def P : H →L[ℂ] R.fixedSpace := R.fixedSpace.orthogonalProjectionOnto

lemma P_inner (x : H) (v : R.fixedSpace) : ⟪R.P x,v⟫_ℂ = ⟪x,(v:H)⟫_ℂ :=
  Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right v x

lemma inner_P (x : H) (v : R.fixedSpace) : ⟪v,R.P x⟫_ℂ = ⟪(v:H),x⟫_ℂ :=
  Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left v x

lemma P_fixed (v : R.fixedSpace) : R.P v = v :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v

lemma P_shift (a : X) (x : H) : R.P (R.U a x) = R.P x := by
  apply ext_inner_right ℂ
  intro v
  rw [R.P_inner,R.P_inner,← R.fixed_mem v a,LinearIsometryEquiv.inner_map_map]
  rw [R.fixed_mem]

lemma P_bound (x : H) : ‖R.P x‖ ≤ ‖x‖ :=
  R.fixedSpace.norm_orthogonalProjectionOnto_apply_le x

end ChargeLimit.Spectral.Rep
