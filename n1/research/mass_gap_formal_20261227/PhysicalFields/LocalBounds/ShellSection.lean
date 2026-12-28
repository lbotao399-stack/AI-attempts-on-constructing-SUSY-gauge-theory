import LocalBounds.ShellTensor
import Mathlib.Algebra.Module.Projective
/-! A linear choice of tensor representatives need only agree with
the original shell readings eventually, separately for each probe.
Early radii at which the supports meet impose no Ward assumption. -/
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

abbrev Compose.shellReadings (U V I : Type) [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] := ℕ → U →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] I → ℂ

def Compose.shellByParts (R : RotationFields V) (F : RotationTests U)
    (L : shellReadings U V I) : Prop :=
  ∀ i h x O j, ∀ᶠ n in atTop,
    L n h (R.p i x) O j = -L n (F.p i h) x O j ∧
    L n h (R.d i x) O j = -L n (F.d i h) x O j

theorem Compose.shell_section (R : RotationFields V) (F : RotationTests U) :
    ∃ s : shellTensor R F →ₗ[ℂ] U ⊗[ℂ] V, ∀ w, (shellRelations R F).mkQ (s w) = w := by
  obtain ⟨s,hs⟩ := (shellRelations R F).mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (shellRelations R F).mkQ_surjective)
  exact ⟨s,fun w => DFunLike.congr_fun hs w⟩

def Compose.shellProbe (R : RotationFields V) (F : RotationTests U) (L : shellReadings U V I)
    (n : ℕ) : shellTensor R F →ₗ[ℂ] V →ₗ[ℂ] I → ℂ :=
  (TensorProduct.lift (L n)).comp (shell_section R F).choose

variable {L : shellReadings U V I}

theorem Compose.shell_null (parts : shellByParts R F L)
    {u : U ⊗[ℂ] V} (hu : u ∈ shellRelations R F) (O : V) (j : I) :
    ∀ᶠ n in atTop, TensorProduct.lift (L n) u O j = 0 := by
  unfold shellRelations at hu
  induction hu using Submodule.span_induction with
  | mem u h =>
    obtain ⟨i,a,x,hx⟩ := h
    filter_upwards [parts i a x O j] with n hn
    rcases hx with rfl|rfl <;> simp [hn.1,hn.2]
  | zero => simp
  | add u v _ _ a b =>
    filter_upwards [a,b] with n ha hb
    simp [ha,hb]
  | smul c u _ a =>
    filter_upwards [a] with n ha
    simp [ha]

theorem Compose.shell_probe_pair (parts : shellByParts R F L)
    (h : U) (x O : V) (j : I) :
    ∀ᶠ n in atTop, shellProbe R F L n (shellPair R F h x) O j = L n h x O j := by
  let w := shellPair R F h x
  have mem : (shell_section R F).choose w - h ⊗ₜ[ℂ] x ∈ shellRelations R F := by
    rw [← Submodule.Quotient.mk_eq_zero,← Submodule.mkQ_apply,map_sub,
      (shell_section R F).choose_spec,sub_eq_zero]
    rfl
  filter_upwards [shell_null parts mem O j] with n hn
  rw [map_sub,LinearMap.sub_apply,Pi.sub_apply,sub_eq_zero] at hn
  exact hn

#print axioms XuGap.Compose.shell_section
#print axioms XuGap.Compose.shell_null
#print axioms XuGap.Compose.shell_probe_pair
end XuGap
