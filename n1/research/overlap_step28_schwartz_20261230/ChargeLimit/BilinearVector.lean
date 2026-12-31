import ChargeLimit.InteractionNumbers
import ChargeLimit.MovingTest
import ChargeLimit.Distant

/-! Positivity after subtracting the one-point contribution.
The linear vector here uses exactly the upper bilinear in the target. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.Ordered
open Physical
variable {T : QuantumTheory} (W : IsWightman T)

def applied : Test →L[ℂ] T.H :=
  fieldCLM (kin W) W.tempered (.bilinear true) (vacuum (kin W))

def fluctuation : Test →L[ℂ] T.H :=
  applied W - ((innerSL ℂ T.vacuum).comp (applied W)).smulRight T.vacuum

lemma fluctuation_apply (f : Test) :
    fluctuation W f = applied W f - ⟪T.vacuum,applied W f⟫_ℂ • T.vacuum := rfl

lemma centered (f : Test) : ⟪T.vacuum,fluctuation W f⟫_ℂ = 0 := by
  rw [fluctuation_apply,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,W.vacuum_unit]
  simp

theorem connected_inner (f g : Test) :
    connected (vacuumNumber (kin W)) f g = ⟪fluctuation W (mirror f),fluctuation W g⟫_ℂ := by
  have he := field_adj (kin W) (.bilinear false) f
  rw [bilinear_dagger,Bool.not_false] at he
  let Ω := vacuum (kin W)
  let B := T.field (.bilinear true) g
  rw [fluctuation_apply W (mirror f),inner_sub_left,inner_smul_left,centered,mul_zero,sub_zero,
    fluctuation_apply,inner_sub_right,inner_smul_right,mul_comm]
  change T.twoPoint Ω f g = ⟪(T.field (.bilinear true) (mirror f) Ω:T.H),(B Ω:T.H)⟫_ℂ -
    ⟪(T.field (.bilinear true) (mirror f) Ω:T.H),(Ω:T.H)⟫_ℂ * ⟪(Ω:T.H),(B Ω:T.H)⟫_ℂ
  rw [he Ω (B Ω),he Ω Ω]
  rfl

lemma mirror_twice (f : Test) : mirror (mirror f) = f := by ext x; simp

theorem connected_norm (f : Test) :
    connected (vacuumNumber (kin W)) (mirror f) f = (‖fluctuation W f‖^2:ℂ) := by
  rw [connected_inner W,mirror_twice,inner_self_eq_norm_sq_to_K]
  rfl

lemma applied_translate (a : X) (f : Test) :
    applied W (shiftBy a f) = T.poincare a 1 (applied W f) := by
  have he := shift_field (kin W) a (.bilinear true) f (vacuum (kin W))
  rw [fixed] at he
  exact congrArg Subtype.val he.symm

lemma fluctuation_translate (a : X) (f : Test) :
    fluctuation W (shiftBy a f) = T.poincare a 1 (fluctuation W f) := by
  have he : ⟪T.vacuum,T.poincare a 1 (applied W f)⟫_ℂ = ⟪T.vacuum,applied W f⟫_ℂ := by
    exact (congrArg (fun x => ⟪x,T.poincare a 1 (applied W f)⟫_ℂ)
      (W.vacuum_invariant a 1).symm).trans ((T.poincare a 1).inner_map_map _ _)
  rw [fluctuation_apply,applied_translate,he,fluctuation_apply,map_sub,map_smul,W.vacuum_invariant]

end ChargeLimit.Ordered
