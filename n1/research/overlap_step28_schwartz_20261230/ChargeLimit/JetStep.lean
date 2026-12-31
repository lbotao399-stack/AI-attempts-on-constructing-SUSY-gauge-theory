import ChargeLimit.JetShift
import ChargeLimit.JetDifference

/-! One spatial jet costs two equal positive time increments.
Iteration takes place entirely in the formal derivative subspace. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat.Jets
open Complex
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t r c : ℝ}
variable {H P : D →ₗ[ℂ] D} {a : Three} {x y : D} {j k m n : ℕ}
variable {L : Submodule ℂ D}

namespace Motion
variable (b : Motion G S H P a)
include b

lemma heat_deriv (ht : 0 < t) (x : D) :
    HasDerivAt (heatEntry G S x) (-moment G S H t x) t := b.real_time ht x x

lemma moment_deriv (ht : 0 < t) (x : D) :
    HasDerivAt (fun r => moment G S H r x) (-heatEntry G S (H x) t) t := by
  have h := b.real_time ht x (H x)
  rw [b.sym_time ht] at h
  exact h

lemma decreasing_heat (q : Positive G S H P L) (hx : x ∈ L) :
    AntitoneOn (heatEntry G S x) (Ioi 0) :=
  decreasing (fun _ hr => b.heat_deriv hr x)
    (fun r hr => neg_nonpos.mpr ((abs_nonneg _).trans (q.bound x hx r hr)))

theorem step (q : Positive G S H P L) (hx : x ∈ L)
    (ht : 0 < t) (hs : 0 < s) : s^2 * heatEntry G S (P x) (t+s+s) ≤ heatEntry G S x t :=
  second_difference (fun _ hr => b.heat_nonneg hr x) (fun _ hr => b.heat_deriv hr x)
    (fun r hr => (abs_nonneg _).trans (q.bound x hx r hr))
    (fun _ hr => b.moment_deriv hr x) (fun _ hr => b.square q hx hr)
    (b.decreasing_heat q (q.space x hx)) (fun _ hr => b.heat_nonneg hr (P x)) ht hs

theorem iterate (q : Positive G S H P L) (hx : x ∈ L)
    (ht : 0 < t) (hs : 0 < s) (n : ℕ) :
    (s^n)^2 * heatEntry G S (P^[n] x) (t+2*n*s) ≤ heatEntry G S x t := by
  induction n generalizing x t with
  | zero => simp
  | succ n ih =>
    have he : t+2*(↑(n+1):ℝ)*s = t+s+s+2*n*s := by push_cast; ring
    rw [Function.iterate_succ_apply,he,pow_succ' s n,mul_pow,mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left
      (ih (q.space x hx) (add_pos (add_pos ht hs) hs)) (sq_nonneg s)) (b.step q hx ht hs)

end Motion
end ChargeLimit.Heat.Jets
