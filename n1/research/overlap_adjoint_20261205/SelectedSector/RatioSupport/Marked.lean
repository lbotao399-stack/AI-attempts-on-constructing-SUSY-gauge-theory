import RatioSupport.Labels

/-! Total weight at a fixed starting coordinate. A prescribed-site test can subsequently use any part of the list. -/
namespace XuGap.RatioSupport
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851
variable {m : ℕ} [NeZero m] {x y z : Site m} {r H : ℕ}
variable {G : Type} (cell : G → Site m)
open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open Matrix
open WindowJets (Geometry Bounds decay)
variable {I Γ : Type} {σ α τ u a b M B L D K : ℝ} {A : Matrix G G ℝ}
variable (loc : I ↪ G) (p : RatioLabel G I → ℝ)
variable {P S : ℝ}
  (hp : ∀ q, 0 ≤ p q) (hP : 0 ≤ P)
  (lin : ∀ i, p (.linear i) ≤ L)
  (quad : ∀ i j x l, p (.quadratic i j x l) ≤
    P * actualRatioChain (decay (separation cell) (σ/2) a) (-decay (separation cell) (σ/2) b)
      (loc i) (loc j) (x::l))

include quad in
theorem quadratic (u : ℝ) (i j : I) (x : G) (l : List G) :
    marked cell u σ loc p (.quadratic i j x l) ≤ (Real.exp u * P) *
      actualRatioChain (decay (separation cell) (σ/4) (Real.exp u*a))
        (-decay (separation cell) (σ/4) (Real.exp u*b)) (loc i) (loc j) (x::l) := by
  rw [marked,start,rest]
  have hw : 0 ≤ walk cell u σ (loc i) (x::(l++[loc j])) := Real.exp_nonneg _
  refine (mul_le_mul_of_nonneg_left (quad i j x l) hw).trans_eq ?_
  rw [mul_left_comm,← List.cons_append,ordered]
  ring

variable [Fintype I] [DecidableEq I] [Fintype Γ] [Fintype G] [DecidableEq G]
  (lab : Γ ↪ RatioLabel G I) (geo : Geometry (separation cell))
  (ha : 0 ≤ a) (hb : 0 ≤ b) (hS : 0 ≤ S)
  (shell : ∀ i, ∑ j, Real.exp (-(σ/4)*separation cell i j) ≤ S)

include hp hP lin quad geo ha hb hS shell in
theorem charge (small : Real.exp u*b*S < 1) (k : I) :
    (∑ γ, endpointMult (ratioEndpoints (lab γ)) k * marked cell u σ loc p (lab γ)) ≤
      Real.exp u * L + 2*(Real.exp u*P) *
        ((Real.exp u*b*S)/(1-Real.exp u*b*S) * (Real.exp u*a*S)) := by
  have e (w : ℝ) (hw : 0 ≤ w) : Bounds (separation cell) 0
      (decay (separation cell) (σ/4) (Real.exp u*w)) (Real.exp u*w*S) :=
    WindowJets.decay_bounds geo (by positivity) hS (by simpa using shell)
  exact RatioWords.charge geo le_rfl (e a ha) (e b hb) loc (marked cell u σ loc p)
    (marked_nn cell loc p hp) (by positivity) (line cell loc p lin)
    (quadratic cell loc p quad u) lab small k

end
end XuGap.RatioSupport
#print axioms XuGap.RatioSupport.quadratic
#print axioms XuGap.RatioSupport.charge
