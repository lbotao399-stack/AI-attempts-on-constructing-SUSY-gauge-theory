import ChargeLimit.ContactLocal
import SchwartzKernel.Basic

/-! Translating a joint test costs only a polynomial in the
displacement in each Schwartz seminorm. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite

open Filter Ordered
open scoped SchwartzMap Topology

variable {ι : Type} {l : Filter ι} {n : ι → ℕ+} {u β : ι → ℝ} {z : ι → ℂ}
variable {c : SU2 → ℝ} {i k : Fin 4} {A B : ι → ℂ}
variable {m j : ℕ}

open SchwartzKernel MeasureTheory

namespace Blind

def move (z : Paper.Space) (g : 𝓢(Points 2,ℂ)) : 𝓢(Points 2,ℂ) :=
  g.compSubConstCLM ℂ (fun _ => z)

lemma move_apply (z : Paper.Space) (g : 𝓢(Points 2,ℂ)) (x : Points 2) :
    move z g x = g (fun j => x j - z) := rfl

lemma move_trace (z : Paper.Space) (g : 𝓢(Points 2,ℂ)) :
    delta (move z g) = delta g := by
  rw [delta_apply,delta_apply,trace,trace]
  simpa only [move_apply,sub_eq_add_neg] using
    integral_add_right_eq_self (μ:=MeasureTheory.volume)
      (fun y : Paper.Space => g fun _ => y) (-z)

theorem move_cost (z : Paper.Space) (g : 𝓢(Points 2,ℂ)) (m : ℕ) :
    sn m (move z g) ≤ (1+‖z‖)^m * (2^m * sn m g) := by
  have hg := sn_nonneg m g
  refine sn_le (by positivity) fun p hp q hq x => ?_
  let c : Points 2 := fun _ => z
  have hc : ‖c‖ ≤ ‖z‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => le_rfl
  have hh : ‖x‖ ≤ (1+‖z‖) * (1+‖x-c‖) := by
    have hx : ‖x‖ ≤ ‖x-c‖ + ‖c‖ := by simpa using norm_add_le (x-c) c
    nlinarith [mul_nonneg (norm_nonneg z) (norm_nonneg (x-c))]
  have he : ⇑(move z g) = fun y => g (y-c) := rfl
  rw [he,iteratedFDeriv_comp_sub]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hh p)
    (norm_nonneg _)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul (pow_le_pow_right₀ (by simp) hp) (pow_le_sn hp hq g _)
    (by positivity) (by positivity)

end Blind
end ChargeLimit.Contact
