import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace XuGap.NativePairBand7WeightedRead947
noncomputable section
open scoped BigOperators InnerProductSpace
variable {X H:Type*} [Fintype X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
abbrev Field (X H:Type*):=PiLp 2 (fun _:X=>H)

/-- Literal unscaled site multiplication in the actual finite L² field. -/
def siteMul (f:X→ℂ) (z:Field X H):Field X H :=
  (WithLp.equiv 2 _).symm (fun x=>f x • z x)

theorem siteMul_norm (f:X→ℂ) (z:Field X H) (B:ℝ)
    (hB:0≤B) (hf:∀ x,‖f x‖≤B):‖siteMul f z‖≤B*‖z‖:=by
  have hsq:‖siteMul f z‖^2≤(B*‖z‖)^2:=by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    change ‖f x • z x‖^2≤B^2*‖z x‖^2
    rw [norm_smul,mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [hf x,norm_nonneg (f x)]) (sq_nonneg _)
  nlinarith [norm_nonneg (siteMul f z),mul_nonneg hB (norm_nonneg z)]

/-- The literal site-weighted sum of inner products is the full Hilbert
space form, without any volume factor. -/
theorem siteMul_inner (f:X→ℂ) (u v:Field X H):
    ⟪u,siteMul f v⟫_ℂ=∑ x,f x*⟪u x,v x⟫_ℂ:=by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro x _
  change ⟪u x,f x • v x⟫_ℂ=_
  rw [inner_smul_right]

theorem siteMul_sub (f:X→ℂ) (u v:Field X H):
    siteMul f (u-v)=siteMul f u-siteMul f v:=by
  ext x
  change f x • (u x-v x)=f x • u x-f x • v x
  exact smul_sub _ _ _

/-- Bound the actual Band(7) projected sample compression errors with
literal finite L² errors, independently of the number of sites. -/
theorem siteWeighted_error (f:X→ℂ) (u v u' v':Field X H) (B:ℝ)
    (hB:0≤B) (hf:∀ x,‖f x‖≤B):
    ‖(∑ x,f x*⟪u x,v x⟫_ℂ)-(∑ x,f x*⟪u' x,v' x⟫_ℂ)‖
      ≤ B*(‖u-u'‖*‖v‖+‖u'‖*‖v-v'‖):=by
  rw [←siteMul_inner,←siteMul_inner]
  have h:⟪u,siteMul f v⟫_ℂ-⟪u',siteMul f v'⟫_ℂ
      =⟪u-u',siteMul f v⟫_ℂ+⟪u',siteMul f (v-v')⟫_ℂ:=by
    rw [siteMul_sub,inner_sub_left,inner_sub_right]
    ring
  rw [h]
  calc
    _≤‖⟪u-u',siteMul f v⟫_ℂ‖+‖⟪u',siteMul f (v-v')⟫_ℂ‖:=norm_add_le _ _
    _≤‖u-u'‖*‖siteMul f v‖+‖u'‖*‖siteMul f (v-v')‖:=
      add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _≤‖u-u'‖*(B*‖v‖)+‖u'‖*(B*‖v-v'‖):=
      add_le_add (mul_le_mul_of_nonneg_left (siteMul_norm f v B hB hf) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (siteMul_norm f (v-v') B hB hf) (norm_nonneg _))
    _=_:=by ring
end
end XuGap.NativePairBand7WeightedRead947
#print axioms XuGap.NativePairBand7WeightedRead947.siteMul_norm
#print axioms XuGap.NativePairBand7WeightedRead947.siteMul_inner
#print axioms XuGap.NativePairBand7WeightedRead947.siteMul_sub
#print axioms XuGap.NativePairBand7WeightedRead947.siteWeighted_error
