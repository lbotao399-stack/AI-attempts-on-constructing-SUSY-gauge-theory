import Endpoint.Loose
import Endpoint.Lists

/-! Unrestricted endpoint on the same retained vector. The number of fine heights never appears in the bound. -/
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
open Matrix ExteriorRead
variable {ι η β : Type} [Fintype ι] [Fintype η] [Fintype β] [DecidableEq β]
  {R A t m d n o u D : ℝ} {z : α} {c : σ → ℝ} {l : List α}

structure Input (w p : α → σ → ℝ) (b : α × σ → α × σ → ℂ)
    (l : List α) (z : α) (Y : List (α × σ) → F) (C : α × σ → F → F)
    (P : α → Frame σ β R) (V : Matrix η ι ℂ) (B : Matrix ι β ℂ)
    (K J : Matrix β β ℂ) (X : Matrix ι β ℂ)
    (m d n o u A t : ℝ) (c : σ → ℝ) where
  mass : 0 < m
  dim : 0 ≤ d
  norm : 0 < n
  odd : 0 ≤ o
  slope : 0 ≤ u
  radius : 0 ≤ R
  growth : 1 ≤ A
  scale : 0 ≤ t
  small : t ≤ 1
  expand : expands b C Y
  op : ∀ x i v, ‖C (x,i) v‖ ≤ p x i * ‖v‖
  empty : ‖Y []‖ = n
  circle : K + Kᴴ = (2 * (m : ℂ)) • (K * Kᴴ)
  charge : J * Jᴴ = 1
  parity : Split V (V*(B*K*Bᴴ)) d n o
  lower : ∀ x i, 0 ≤ w x i
  upper : ∀ x i, w x i ≤ 1
  diagonal : ∀ a ∈ l, ∀ x i j, i ≠ j → b (a,i) (x,j) = 0
  edge : ∀ a ∈ l, ∀ x i, c i * ‖b (a,i) (x,i)‖ ≤ (P a).r i * (P x).r i
  radial : ∀ a ∈ l, ∀ i, w a i ≤ u * c i
  pair : u * R^2 ≤ A*t
  point : ∀ a ∈ l, ∀ i, w a i * p a i ≤ ‖col X (P a) i‖
  column : R^2 * energy X ≤ (A*t)^2
  last : ∀ i, ‖Y [(z,i)]‖ = ‖col (V * (B*K*J)) (P z) i‖

variable {P : α → Frame σ β R} {V : Matrix η ι ℂ} {T : Matrix ι β ℂ}
  {K J : Matrix β β ℂ} {X : Matrix ι β ℂ}
  (Q : Input w p b l z Y C P V T K J X m d n o u A t c)

include Q

theorem Input.paid (a : α) (ha : a ∈ l) : charged w p b (A*t) a :=
  input_prices P X Q.radius Q.slope
    (mul_nonneg (zero_le_one.trans Q.growth) Q.scale) Q.lower Q.upper
    (Q.diagonal a ha) (Q.edge a ha) (Q.radial a ha) Q.pair (Q.point a ha) Q.column

theorem Input.endpoint : m * value w Y [z] ^ 2 ≤ 2*d*R^2*n*o :=
  free_single V T K J _ Q.mass.le Q.circle Q.charge Q.parity Q.dim Q.norm.le Q.odd
    Q.lower (Q.upper z) Q.last

theorem Input.recurrence : value w Y (l ++ [z]) ≤
    bound A t (n + value w Y [z]) 0 (l.length+1) := by
  have h := one_free Q.growth Q.scale Q.small Q.lower Q.expand Q.op l Q.paid z
  rwa [Q.empty] at h

#print axioms Endpoint.Input
#print axioms Endpoint.Input.paid
#print axioms Endpoint.Input.endpoint
#print axioms Endpoint.Input.recurrence

end Endpoint
end
