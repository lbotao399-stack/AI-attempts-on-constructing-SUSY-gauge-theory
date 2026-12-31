import ChargeLimit.ChannelDifference

/-! The equality T−S = 4 F_{μν} γ_ν as a matrix identity on every alternating curvature, after projecting the output. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}

lemma force_entry (c : Bool) (μ r s : Fin 4) :
    force c μ r s =
      (1/2:ℂ) • ((if μ = r then proj c * gamma s else 0) -
                 (if μ = s then proj c * gamma r else 0)) := by
  simp only [force,Pi.smul_apply,Pi.sub_apply,difference,smul_smul]
  norm_num

def contract (A : Kernel) (μ : Fin 4) (F : Fin 4 → Fin 4 → ℂ) :=
  ∑ r, ∑ s, F r s • A μ r s

theorem force_contract (c : Bool) (μ : Fin 4) {F : Fin 4 → Fin 4 → ℂ}
    (hf : ∀ r s, F s r = -F r s) :
    contract (force c) μ F = ∑ s, F μ s • (proj c * gamma s) := by
  simp only [contract,force_entry,smul_comm (F _ _) (1/2:ℂ),← Finset.smul_sum,
    smul_sub,smul_ite,smul_zero,Finset.sum_sub_distrib,← Finset.ite_sum_zero,
    Finset.sum_ite_eq,Finset.mem_univ,if_true]
  simp only [hf μ,neg_smul,Finset.sum_neg_distrib]
  module

theorem ordered_products (c : Bool) (μ : Fin 4) {F : Fin 4 → Fin 4 → ℂ}
    (hf : ∀ r s, F s r = -F r s) :
    contract (T c) μ F - contract (S c) μ F =
      (4:ℂ) • ∑ s, F μ s • (proj c * gamma s) := by
  rw [← force_contract c μ hf]
  simp only [contract,← Finset.sum_sub_distrib,Finset.smul_sum,← smul_sub,
    force,Pi.smul_apply,Pi.sub_apply,smul_comm (F _ _) (1/4:ℂ)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by module

end ChargeLimit.Channel
