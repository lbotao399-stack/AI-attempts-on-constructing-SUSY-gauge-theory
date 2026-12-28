import LocalBounds.ShellSection
/-! The shell Ward and flux identities descend from ordinary
pair measurements. The flux is the unreduced stress expression
of RotationFlux, with its original angular signs. -/
noncomputable section
open Filter Topology Set TensorProduct
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups TensorProduct
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {U V W I : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {R : RotationFields V} {F : RotationTests U} {A : SL2 →* (V ≃ₗ[ℂ] V)}

variable {L : shellReadings U V I} {move : I → I} {Γ : Module.End ℂ V}

def Compose.pairWard (R : RotationFields V) (Γ : Module.End ℂ V)
    (move : I → I) (L : shellReadings U V I) : Prop :=
  ∀ h x O j, ∀ᶠ n in atTop,
    L n h (R.q x) O j + L n h (Γ x) (R.q O) j = L n h x O (move j)

theorem Compose.shell_ward_all (parts : shellByParts R F L) (ward : pairWard R Γ move L)
    (qd : ∀ i x, R.q (R.d i x) = R.d i (R.q x))
    (gp : ∀ i x, Γ (R.p i x) = R.p i (Γ x)) (gd : ∀ i x, Γ (R.d i x) = R.d i (Γ x))
    (w : shellTensor R F) (O : V) (j : I) :
    ∀ᶠ n in atTop, shellProbe R F L n (shellOperation R F R.q R.qp qd w) O j +
      shellProbe R F L n (shellOperation R F Γ gp gd w) (R.q O) j =
        shellProbe R F L n w O (move j) := by
  induction w using shell_induction with
  | zero => simp
  | pure h x =>
    filter_upwards [ward h x O j,shell_probe_pair parts h (R.q x) O j,
      shell_probe_pair parts h (Γ x) (R.q O) j,shell_probe_pair parts h x O (move j)]
      with n eq a b c
    rw [shell_operation_pair,shell_operation_pair,a,b,c,eq]
  | add a b ha hb =>
    filter_upwards [ha,hb] with n fa fb
    simp only [map_add,LinearMap.add_apply,Pi.add_apply]
    rw [add_add_add_comm,fa,fb]

theorem Compose.flux_map (R : RotationFields V) (F : RotationTests U)
    (L : U ⊗[ℂ] V →ₗ[ℂ] W) :
    L (R.flux F (TensorProduct.mk ℂ U V)) = R.flux F ((TensorProduct.mk ℂ U V).compr₂ L) := by
  simp only [RotationFields.flux,RotationFields.fluxRow,map_sub,map_add,LinearMap.compr₂_apply]

theorem Compose.shell_probe_flux (parts : shellByParts R F L) (O : V) (j : I) :
    ∀ᶠ n in atTop, shellProbe R F L n (R.flux F (shellPair R F)) O j =
      R.flux F (L n) O j := by
  let v := R.flux F (TensorProduct.mk ℂ U V)
  have mem : (shell_section R F).choose ((shellRelations R F).mkQ v) - v ∈
      shellRelations R F := by
    rw [← Submodule.Quotient.mk_eq_zero,← Submodule.mkQ_apply,map_sub,
      (shell_section R F).choose_spec,sub_self]
  filter_upwards [shell_null parts mem O j] with n hn
  rw [map_sub,LinearMap.sub_apply,Pi.sub_apply,sub_eq_zero] at hn
  have eq : (TensorProduct.mk ℂ U V).compr₂ (TensorProduct.lift (L n)) = L n := by
    ext
    rfl
  have f : TensorProduct.lift (L n) v = R.flux F (L n) := by
    unfold v
    rw [flux_map,eq]
  rw [f] at hn
  rw [shellPair,← flux_map]
  exact hn

#print axioms XuGap.Compose.shell_ward_all
#print axioms XuGap.Compose.flux_map
#print axioms XuGap.Compose.shell_probe_flux
end XuGap
