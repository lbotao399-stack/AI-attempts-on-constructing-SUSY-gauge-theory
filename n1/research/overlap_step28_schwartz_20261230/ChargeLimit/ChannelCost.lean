import ChargeLimit.ChannelTaylor

/-! A uniform cubic profile cost with an explicit constant. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}

open Set
variable {a K : ℝ} {f : ℝ → ℂ}

theorem profile_cost (ha : 0 < a) (hf : ContDiff ℝ 3 f)
    (hk : ∀ y ∈ Icc (-a) a, ‖iteratedDeriv 3 f y‖ ≤ K) :
    ‖(a:ℂ) * _root_.deriv f 0 - (f a - f (-a)) / 2‖ ≤ K * a^3 / 2 := by
  have hf' : ContDiff ℝ 3 (fun x => f (-x)) := hf.comp contDiff_id.neg
  have he := taylor2_bound (K:=K) ha hf (fun y hy =>
    hk y ⟨le_trans (neg_nonpos.mpr ha.le) hy.1,hy.2⟩)
  have hg := taylor2_bound (K:=K) ha hf' (fun y hy => by
    rw [iteratedDeriv_comp_neg]
    simpa [Complex.real_smul] using hk (-y) ⟨neg_le_neg hy.2,
      le_trans (neg_nonpos.mpr hy.1) ha.le⟩)
  let g := fun x => f (-x)
  have hd : (a:ℂ) * _root_.deriv f 0 - (f a - f (-a)) / 2 =
      ((g a - taylor2 g a) - (f a - taylor2 f a)) / 2 := by
    unfold g
    linear_combination (-1/2:ℂ) * taylor_flip f a
  rw [hd,norm_div,Complex.norm_ofNat]
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr ((norm_sub_le _ _).trans
    ((add_le_add hg he).trans (by linarith)))

end ChargeLimit.Channel
