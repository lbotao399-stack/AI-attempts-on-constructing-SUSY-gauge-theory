import Endpoint.Twice
import Endpoint.Subtract

/-! The two free labels enter only at lengths one and two. All preceding labels use their original costs. -/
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

theorem two_free (ha : 1 ≤ A) (ht : 0 ≤ t) (hs : t ≤ 1)
    (hw : ∀ x i, 0 ≤ w x i) (h : expands b C Y)
    (hc : ∀ x i v, ‖C (x,i) v‖ ≤ p x i * ‖v‖)
    (h₀ : ‖Y []‖ ≤ X)
    (hl : ∀ a ∈ l, charged w p b (A*t) a)
    (h₁ : ∀ a ∈ l ++ [x,y], value w Y [a] ≤ A*X)
    (h₂ : value w Y [x,y] ≤ secondBound A t X 2) :
    value w Y (l ++ [x,y]) ≤ secondBound A t X (l ++ [x,y]).length := by
  have e := (norm_nonneg _).trans h₀
  refine extended hw h hc (mul_nonneg (zero_le_one.trans ha) ht) _
    ?_ (last_step ha ht hs e) _ _ rfl ?_ ?_
  · simpa [secondBound] using h₀
  · exact admit_last x y hl h₂ (fun a h' b h'' =>
      charged_pair ha hs hw h hc h₀ a b (h₁ b h'') (hl a h'))
  intro a h'
  simpa [secondBound] using h₁ a h'

theorem charged_same (he : ∀ i, b' (a,i) = b (a,i)) (h : charged w p b B a) :
    charged w p b' B a := by
  refine ⟨h.1,fun z => ?_⟩
  simpa only [line,he] using h.2 z

theorem reduced_cost (ha : 1 ≤ A) (ht : 0 ≤ t) (hs : t ≤ 1)
    (hw : ∀ x i, 0 ≤ w x i) (h : expands b C Y) (h' : expands b' C Z)
    (hc : ∀ x i v, ‖C (x,i) v‖ ≤ p x i * ‖v‖)
    (he : ∀ a ∈ l, ∀ i, b' (a,i) = b (a,i)) (e : Z [] = Y [])
    (h₀ : ‖Y []‖ ≤ X)
    (hl : ∀ a ∈ l, charged w p b (A*t) a)
    (h₁ : ∀ a ∈ l ++ [x,y], value w Y [a] ≤ A*X)
    (h₂ : value w Z [x,y] ≤ secondBound A t X 2) :
    value w Z (l ++ [x,y]) ≤ secondBound A t X (l ++ [x,y]).length := by
  refine two_free ha ht hs hw h' hc (e ▸ h₀)
    (fun a k => charged_same (he a k) (hl a k)) ?_ h₂
  intro a j
  have m (i : σ) : Z [(a,i)] = Y [(a,i)] := by
    rw [h',h,e,cross,cross]
  simpa only [value,run,m] using h₁ a j

#print axioms Endpoint.two_free
#print axioms Endpoint.charged_same
#print axioms Endpoint.reduced_cost

end Endpoint
end
