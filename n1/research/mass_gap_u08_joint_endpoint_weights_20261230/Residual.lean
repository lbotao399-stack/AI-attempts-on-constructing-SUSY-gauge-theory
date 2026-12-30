import Endpoint.Parallel

/-! A linear bound under the original even and odd readings for two unrestricted endpoints plus any fixed paid prefix. -/
noncomputable section
namespace Endpoint
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Finset
variable {α σ : Type} [Fintype σ] {w : α → σ → ℝ}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {b : α × σ → α × σ → ℂ}
  {Y : List (α × σ) → F} {a : α} {B : ℝ}
variable {C : α × σ → F → F} {p : α → σ → ℝ}
variable {A t X : ℝ} {x y : α} {l : List α} {Z : List (α × σ) → F}
  {b' : α × σ → α × σ → ℂ}
variable {m n T : ℝ}

theorem paid_once {a n T m : ℝ} (hm : 0 < m) (hn : 0 < n) (ht : 0 ≤ T)
    (h : m*a^2 ≤ n*T) : a ≤ n + T/m := by
  have h' : a^2 ≤ n*(T/m) := by
    rw [← mul_div_assoc,le_div_iff₀ hm,mul_comm]
    exact h
  have ha : a^2 ≤ (n+T/m)^2 := by linarith only [h',sq_nonneg (n-T/m),sq_nonneg a]
  exact le_of_sq_le_sq ha (by positivity)

theorem rest_cost (ha : 1 ≤ A) (ht : 0 ≤ t) (hs : t ≤ 1)
    (hw : ∀ x i, 0 ≤ w x i) (h : expands b C Y) (h' : expands b' C Z)
    (hc : ∀ x i v, ‖C (x,i) v‖ ≤ p x i * ‖v‖)
    (lin : ∀ i u v (s : ℂ), C i (u - s • v) = C i u - s • C i v)
    (he : ∀ a ∈ l, ∀ i, b' (a,i) = b (a,i)) (e : Z [] = Y [])
    (h₀ : ‖Y []‖ = n)
    (hl : ∀ a ∈ l, charged w p b (A*t) a)
    (hm : 0 < m) (hn : 0 < n) (hT : 0 ≤ T)
    (h₁ : ∀ a ∈ l ++ [x,y], m*value w Y [a]^2 ≤ n*T)
    (h₂ : ∀ i j, n * ‖Z [(x,i),(y,j)]‖ ≤ ‖Y [(x,i)]‖ * ‖Y [(y,j)]‖)
    (r : σ → σ → ℂ) (hd : ∀ i j, b (x,i) (y,j) - b' (x,i) (y,j) = r i j) :
    rest w Y l x y r ≤ secondBound A t (n+T/m) (l ++ [x,y]).length := by
  rw [terminal h h' lin he e r hd]
  refine reduced_cost ha ht hs hw h h' hc he e
    (h₀.trans_le (le_add_of_nonneg_right (by positivity))) hl ?_ ?_
  · intro a j
    exact (paid_once hm hn hT (h₁ a j)).trans (le_mul_of_one_le_left (by positivity) ha)
  have hg := residual_pair hw hn hm
    (h₁ x (by simp)) (h₁ y (by simp)) h₂
  have e₂ : value w Z [x,y] ≤ T/m := (le_div_iff₀ hm).mpr (by rwa [mul_comm])
  refine (e₂.trans (le_add_of_nonneg_left hn.le)).trans ?_
  unfold secondBound
  apply le_mul_of_one_le_left (by positivity)
  norm_num [Nat.factorial]
  nlinarith

#print axioms Endpoint.paid_once
#print axioms Endpoint.rest_cost

end Endpoint
end
