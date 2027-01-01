import RatioSupport.Hit

/-! Charge every hit to its actual starting coordinate. The endpoint budget pays it even for a repeated pair. -/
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
variable [Fintype I] [DecidableEq I] [Fintype Γ] (lab : Γ ↪ RatioLabel G I)
    {S P : ℝ}

omit [Fintype I] in
theorem endpoint (q : RatioLabel G I) : 1 ≤ endpointMult (ratioEndpoints q) (start q) := by
  cases q with
  | linear i => simp [endpointMult,ratioEndpoints,start]
  | quadratic i j _ _ =>
    rw [ratioEndpoints,start,RatioWords.pair,if_pos rfl]
    split <;> norm_num

theorem distribute (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) (hp : ∀ q, 0 ≤ p q)
    (cap : ∀ i, (∑ γ, endpointMult (ratioEndpoints (lab γ)) i * p (lab γ)) ≤ P) :
    (∑ γ, f (start (lab γ)) * p (lab γ)) ≤ (∑ i, f i) * P := by
  calc
    _ ≤ ∑ γ, ∑ i, f i * (endpointMult (ratioEndpoints (lab γ)) i * p (lab γ)) := by
      apply Finset.sum_le_sum
      intro γ _
      refine le_trans (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (hp _) (endpoint (lab γ))) (hf _)) ?_
      exact Finset.single_le_sum (f:=fun i => f i * (endpointMult (ratioEndpoints (lab γ)) i *
        p (lab γ))) (fun i _ => mul_nonneg (hf i) (mul_nonneg (endpointMult_nonneg _ _) (hp _)))
        (Finset.mem_univ _)
    _ ≤ _ := by
      rw [Finset.sum_comm,Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (cap i) (hf i)

end
end XuGap.RatioSupport
#print axioms XuGap.RatioSupport.endpoint
#print axioms XuGap.RatioSupport.distribute
