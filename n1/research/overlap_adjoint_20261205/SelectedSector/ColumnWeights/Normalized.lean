import ColumnWeights.TwoSums

/-! The normalized matrix estimate starts at order one. The normalized force estimate includes order zero. -/
namespace XuGap.ColumnWeights
noncomputable section
open scoped BigOperators

open WindowJets (marked Bounds)
open WickJets (priced)
open Matrix Filter Topology
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N k : ℕ} {x : E} {t D ρ B : ℝ}
    {G I : Type} [Fintype G] [Fintype I] {d : G → G → ℝ} {τ : G → ℝ}
    {U : E → Matrix G G ℝ} {L : Matrix G G ℝ}

theorem Endpoints.normalized (h : Endpoints N x t D τ U L) (b : Bounds d ρ L B)
    (g : WindowJets.Geometry d) (ht : 0 ≤ t) (hd : 0 ≤ D)
    (i : G) (hi : 0 < τ i) (lo : 1 ≤ k) (up : k ≤ N) :
    ((τ i)^k)⁻¹ * (∑ j, Real.exp (ρ*d i j) *
      (‖iteratedFDeriv ℝ k (fun w => U w i j) x‖ +
       ‖iteratedFDeriv ℝ k (fun w => U w j i) x‖)) ≤ D^k*(t*(B+B)) := by
  refine cancel_weight hi k ?_
  rw [← mul_assoc]
  refine pair_sum b g i _ _ (mul_nonneg (pow_nonneg (mul_nonneg hd hi.le) _) ht) ?_ ?_
  · intro j
    rw [mul_assoc]
    exact (h i j).1.active k lo up
  intro j
  rw [mul_assoc]
  exact (h i j).2.active k lo up

theorem normalized_force {f : E → ℝ} {w : ℝ} (hw : 0 < w)
    (h : priced N x (D*w) (t*B) f) (up : k ≤ N) :
    (w^k)⁻¹ * ‖iteratedFDeriv ℝ k f x‖ ≤ D^k*(t*B) :=
  cancel_weight hw k (h.2 k up)

end
end XuGap.ColumnWeights
#print axioms XuGap.ColumnWeights.Endpoints.normalized
#print axioms XuGap.ColumnWeights.normalized_force
