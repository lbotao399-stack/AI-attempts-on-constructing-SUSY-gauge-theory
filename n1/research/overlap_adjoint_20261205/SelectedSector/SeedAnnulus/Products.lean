import SeedAnnulus.Perturb

/-! The transported quadratic products are compared at the actual output scalar. Absolute row and column errors accumulate once on each side. -/
namespace XuGap.SeedAnnulus
noncomputable section
open scoped BigOperators

open Matrix
open scoped Matrix
variable {I J : Type} [Fintype I] [Fintype J]
    {L u ε t : ℝ} {P Q : Matrix I J ℝ} {j : J}

theorem gram (T : Transport P Q j L u ε) {z : J → ℝ}
    (hl : 0 ≤ L) (hu : 0 ≤ u) (he : 0 ≤ ε) (ht : 0 ≤ t) (hz : ∀ k, |z k| ≤ L*t) :
    |((Pᵀ*P) *ᵥ z) j - ((Qᵀ*Q) *ᵥ z) j| ≤ 2*L^3*(u+ε)*t := by
  rw [← mulVec_mulVec,← mulVec_mulVec]
  have h (i : I) (h : P i j ≠ 0) :
      |(P *ᵥ z) i - (Q *ᵥ z) i| ≤ L*(u+ε)*(L*t) := by
    rw [← Pi.sub_apply,← sub_mulVec]
    exact row_action (a := fun k => P i k-Q i k) (T.touched i h) (by positivity) (fun k _ => hz k)
  have k (i : I) : |(Q *ᵥ z) i| ≤ L*(L*t) :=
    row_action (a := Q i) (T.flat i) (by positivity) (fun k _ => hz k)
  exact (perturb T (by positivity) (by positivity) h k).trans_eq (by ring)

theorem linear (T : Transport P Q j L u ε) {x y : I → ℝ} {b d : ℝ}
    (hl : 1 ≤ L) (hu : 0 ≤ u) (hu' : u ≤ 1) (he : 0 ≤ ε)
    (hy : ∀ i, |y i| ≤ L*u) (h : ∀ i, P i j ≠ 0 → |x i-y i| ≤ L*u^2)
    (hb : |b-d| ≤ L*u^2) (eq : (Qᵀ *ᵥ y) j = d) :
    |(Pᵀ *ᵥ x) j - b| ≤ 3*L^2*(u^2+ε) := by
  have hl' := zero_le_one.trans hl
  have e := perturb T (by positivity) (by positivity) h hy
  rw [eq] at e
  rw [abs_sub_comm b] at hb
  refine (abs_sub_le _ d _).trans ((add_le_add e hb).trans ?_)
  have h₁ := mul_le_mul_of_nonneg_left hu' (show 0 ≤ L^2*ε by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hl (show 0 ≤ L*u^2 by positivity)
  linarith only [h₁,h₂,show 0 ≤ L^2*ε by positivity]

end
end XuGap.SeedAnnulus
#print axioms XuGap.SeedAnnulus.gram
#print axioms XuGap.SeedAnnulus.linear
