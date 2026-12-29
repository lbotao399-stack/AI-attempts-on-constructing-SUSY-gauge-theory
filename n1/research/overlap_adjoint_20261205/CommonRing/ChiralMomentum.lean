import XuGap.AxisMotion
import XuGap.WeylActions

/-! The two dotted charges kill the right vector and the left functional. All four physical momentum matrix entries then vanish. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H}

theorem chiral_momentum (S : Superalgebra D) (m : D →ₗ[ℂ] ℂ) (v : D)
    (left : ∀ i w, m (S.bar i w) = 0) (right : ∀ i, S.bar i v = 0) :
    ∀ j, m (S.P j v) = 0 := by
  have z (i j : Fin 2) : m (bispinor S.P i j v) = 0 := by
    have h := congrArg m (LinearMap.congr_fun (S.mixed i j) v)
    simp only [LinearMap.add_apply,Module.End.mul_apply,right,map_zero,left,zero_add,
      LinearMap.smul_apply,map_smul,smul_eq_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left two_ne_zero
  have h₀ := z 0 0
  have h₁ := z 0 1
  have h₂ := z 1 0
  have h₃ := z 1 1
  simp only [bispinor,if_true,show (0:Fin 2) ≠ 1 by decide,show (1:Fin 2) ≠ 0 by decide,
    if_false,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    map_add,map_sub,map_smul,smul_eq_mul] at h₀ h₁ h₂ h₃
  intro j
  fin_cases j
  · change m (S.P 0 v) = 0
    linear_combination (h₀ + h₃) / 2
  · change m (S.P 1 v) = 0
    linear_combination (h₁ + h₂) / 2
  · apply (mul_eq_zero.mp (show Complex.I * m (S.P 2 v) = 0 from ?_)).resolve_left Complex.I_ne_zero
    linear_combination (h₂ - h₁) / 2
  · change m (S.P 3 v) = 0
    linear_combination (h₀ - h₃) / 2

theorem chiral_commute (S : Superalgebra D) (X : Module.End ℂ D)
    (closed : ∀ i, S.dotted i false X = 0) (i : Fin 2) (v : D) :
    S.bar i (X v) = X (S.bar i v) := by
  have h := closed i
  rw [Superalgebra.dotted,rotatedAction,LinearMap.smul_apply,gradedAction_even,
    smul_eq_zero] at h
  exact LinearMap.congr_fun (sub_eq_zero.mp (h.resolve_left (Complex.exp_ne_zero _))) v

#print axioms XuGap.NativeSchwartz.chiral_momentum
#print axioms XuGap.NativeSchwartz.chiral_commute
end XuGap.NativeSchwartz
