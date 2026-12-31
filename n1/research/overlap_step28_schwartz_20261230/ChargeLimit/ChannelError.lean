import ChargeLimit.ChannelCost
import ChargeLimit.ChannelPhysical

/-! Apply the local profile estimate to all directed torus segments. Both endpoint identifications are explicit. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}

variable {N : ℕ+} {f : Lattice N → ℂ} {d : FieldTable N} {a K : ℝ}

def Compatible (a K : ℝ) (f : Lattice N → ℂ) (d : FieldTable N) : Prop :=
  ∀ μ x, ∃ g : ℝ → ℂ, ContDiff ℝ 3 g ∧
    (∀ y ∈ Set.Icc (-a) a, ‖iteratedDeriv 3 g y‖ ≤ K) ∧
    g 0 = f x ∧ g a = f (x + unitStep μ) ∧ g (-a) = f (x - unitStep μ) ∧
    d μ x = (a:ℂ) * _root_.deriv g 0

def mass (J : FieldTable N) : ℝ := ∑ μ, ∑ x, ‖J μ x‖

lemma Compatible.price (h : Compatible a K f d) (ha : 0 < a) (μ : Fin 4) (x : Lattice N) :
    ‖(d-central f) μ x‖ ≤ K * a^3 / 2 := by
  obtain ⟨g,hg,hk,_,hp,hm,hd⟩ := h μ x
  simp only [Pi.sub_apply,central,hd,← hp,← hm]
  exact profile_cost ha hg hk

theorem residual_bound (h : Compatible a K f d) (ha : 0 < a) (J : FieldTable N) :
    ‖residual f d J‖ ≤ K * a^3 / 2 * mass J := by
  simp only [residual,weighted,mass,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (h.price ha μ x) (norm_nonneg _)

theorem error_bound (h : Compatible a K f d) (ha : 0 < a) (r : Read) (J L : FieldTable N) :
    ‖errorTerm r f d J L‖ ≤ K * a^3 / 2 * (‖r 0‖ * mass J + ‖r 1‖ * mass L) := by
  rw [errorTerm]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (residual_bound h ha J) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (residual_bound h ha L) (norm_nonneg _))).trans ?_
  exact le_of_eq (by ring)

end ChargeLimit.Channel
