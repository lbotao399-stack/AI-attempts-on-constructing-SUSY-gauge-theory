import ChargeLimit.ChannelParts

/-! Taylor bounds for the centered profile difference. The profile may be complex. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}

open Set
variable {a K : ℝ} {f : ℝ → ℂ}

def taylor2 (f : ℝ → ℂ) (a : ℝ) :=
  f 0 + (a:ℂ) * _root_.deriv f 0 + (a:ℂ)^2/2 * iteratedDeriv 2 f 0

lemma taylor2_eq (ha : 0 < a) (hf : ContDiff ℝ 3 f) :
    taylorWithinEval f 2 (Icc 0 a) 0 a = taylor2 f a := by
  have e (n : ℕ) (hn : n ≤ 3) :
      iteratedDerivWithin n f (Icc 0 a) 0 = iteratedDeriv n f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ha)
      (hf.of_le (by exact_mod_cast hn)).contDiffAt (left_mem_Icc.mpr ha.le)
  rw [taylorWithinEval_succ,taylorWithinEval_succ,taylor_within_zero_eval,
    e 2 (by decide),e 1 (by decide)]
  norm_num [taylor2,Complex.real_smul]
  left
  ring

lemma taylor2_bound (ha : 0 < a) (hf : ContDiff ℝ 3 f)
    (hk : ∀ y ∈ Icc 0 a, ‖iteratedDeriv 3 f y‖ ≤ K) :
    ‖f a - taylor2 f a‖ ≤ K * a^3 / 2 := by
  have ht := taylor_mean_remainder_bound (n:=2) (C:=K) ha.le
    (f:=f) hf.contDiffOn (right_mem_Icc.mpr ha.le)
  rw [taylor2_eq ha hf] at ht
  have hu (y : ℝ) (hy : y ∈ Icc 0 a) :
      ‖iteratedDerivWithin 3 f (Icc 0 a) y‖ ≤ K := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ha) hf.contDiffAt hy]
    exact hk _ hy
  simpa [Nat.factorial] using ht hu

lemma taylor_flip (f : ℝ → ℂ) (a : ℝ) :
    taylor2 f a - taylor2 (fun x => f (-x)) a = 2 * ((a:ℂ) * _root_.deriv f 0) := by
  simp only [taylor2,← iteratedDeriv_one,iteratedDeriv_comp_neg,neg_zero,Complex.real_smul]
  norm_num
  ring

end ChargeLimit.Channel
