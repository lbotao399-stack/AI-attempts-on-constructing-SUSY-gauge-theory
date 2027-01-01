import ChargeLimit.GreenSolve

/-! Two-sided identities on the free subspace, with a maximum-norm bound uniform also in the chart background. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

variable {F G : Field N}

lemma green_eq (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (F : Field N) :
    L.green hs hx F = L.answer s X F := rfl

lemma green_free (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (F : Field N) :
    Free (L.green hs hx F) := L.answer_free hs hx F

lemma right (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (F : Field N) :
    block c s X (L.green hs hx F) = mask N F := L.answer_eq hs hx F

lemma left (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (hf : Free F) :
    L.green hs hx (block c s X F) = F := by
  apply L.block_injective hs hx (L.green_free hs hx _) hf
  rw [L.right hs hx,(block_free _ _).eq]

theorem bound (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (F : Field N) :
    ‖L.green hs hx F‖ ≤ L.total * ‖F‖ := by
  have he := (L.relax_mixes hs hx F).residual 0
  rw [zero_sub,norm_neg,zero_sub,norm_neg,relax,map_zero,map_zero,zero_sub,norm_neg,
    norm_smul,zero_sub,norm_neg,Real.norm_of_nonneg L.step_pos.le] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (norm_nonneg _) L.step_le).trans (mask_le F)) L.total_pos.le)

theorem operator (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) :
    ‖L.green hs hx‖ ≤ L.total :=
  (L.green hs hx).opNorm_le_bound L.total_pos.le (L.bound hs hx)

theorem outside (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius)
    {i : Index N} {n : ℕ} (h : ∀ j, Near n i j → F j = 0) :
    |L.green hs hx F i| ≤ L.gain n * L.total * ‖F‖ := by
  have hm := L.relax_mixes hs hx F
  have ht := L.relax_cone (Y:=0) (Z:=0) (G:=0) hs hx n (i:=i) h (fun _ _ => rfl)
  have h0 : L.relax s X 0 0 = 0 := by simp [relax]
  rw [Function.iterate_fixed h0] at ht
  have hk := hm n (L.green hs hx F) 0
  rw [L.green_eq hs hx,Function.iterate_fixed (L.answer_fixed hs hx F),sub_zero] at hk
  have he := (norm_le_pi_norm _ i).trans hk
  rw [Pi.sub_apply,ht,Pi.zero_apply,sub_zero,Real.norm_eq_abs] at he
  rw [mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left (L.bound hs hx F) (L.gain_pos _).le)

end Bounds

end ChargeLimit.Chart
