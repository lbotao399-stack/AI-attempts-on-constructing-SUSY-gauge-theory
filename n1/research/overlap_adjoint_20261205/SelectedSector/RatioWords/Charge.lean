import RatioWords.Endpoints

/-! A uniform bound for every selected coordinate, independent of the number and maximal lengths of the chosen words. -/
namespace XuGap.RatioWords
noncomputable section
open scoped BigOperators

open Step17Source.Occupied.Marked
open Matrix ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open WindowJets (Bounds Geometry decay)
variable {G I Γ : Type} {A E : Matrix G G ℝ} {d : G → G → ℝ}
  {σ P Q e a t L H K : ℝ}
variable [Fintype G] [DecidableEq G]
variable (g : Geometry d) (hs : 0 ≤ σ) (b : Bounds d σ A a) (c : Bounds d σ E e)
variable [Fintype I] [DecidableEq I] (loc : I ↪ G) (p : RatioLabel G I → ℝ)
  (hp : ∀ q, 0 ≤ p q) (hP : 0 ≤ P)
  (lin : ∀ i, p (.linear i) ≤ L)
  (quad : ∀ i j x l, p (.quadratic i j x l) ≤ P*actualRatioChain A (-E) (loc i) (loc j) (x::l))
variable [Fintype Γ] (lab : Γ ↪ RatioLabel G I)

theorem geometric (he : 0 ≤ e) (small : e < 1) (ha : 0 ≤ a) (hP : 0 ≤ P) (N : ℕ) :
    (∑ n ∈ Finset.range N, 2 * P * (e^(n+1)*a)) ≤ 2 * P * (e / (1-e) * a) := by
  have h := hasSum_geometric_of_lt_one he small
  have le := (h.summable.sum_le_tsum (Finset.range N) (fun n _ => pow_nonneg he n)).trans_eq
    h.tsum_eq
  rw [← Finset.mul_sum,← Finset.sum_mul,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ ha
  simp_rw [pow_succ',← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left le he

include g hs b c hp hP lin quad in
theorem charge (he : e < 1) (k : I) :
    (∑ γ, endpointMult (ratioEndpoints (lab γ)) k * p (lab γ)) ≤
      L + 2 * P * (e / (1-e) * a) := by
  obtain ⟨N,h⟩ := selected lab (fun q => endpointMult (ratioEndpoints q) k * p q)
    (fun q => mul_nonneg (endpointMult_nonneg _ _) (hp q))
  exact h.trans (add_le_add (single p lin k)
    ((Finset.sum_le_sum (fun n _ => double g hs b c loc p hP quad k n)).trans
      (geometric c.cost he b.cost hP N)))

omit [Fintype I] [Fintype G] [DecidableEq G] in
include hp in
theorem individual (bound : ∀ k, (∑ γ, endpointMult (ratioEndpoints (lab γ)) k * p (lab γ)) ≤ H)
    (γ : Γ) : p (lab γ) ≤ H := by
  have has : ∃ i, 1 ≤ endpointMult (ratioEndpoints (lab γ)) i := by
    cases lab γ with
    | linear i => exact ⟨i,by simp [ratioEndpoints,endpointMult]⟩
    | quadratic i j x l =>
      refine ⟨i,?_⟩
      rw [ratioEndpoints,pair,if_pos rfl]
      split <;> norm_num
  obtain ⟨i,hi⟩ := has
  exact (le_mul_of_one_le_left (hp _) hi).trans
    ((Finset.single_le_sum (f := fun δ => endpointMult (ratioEndpoints (lab δ)) i * p (lab δ))
      (fun _ _ => mul_nonneg (endpointMult_nonneg _ _) (hp _)) (Finset.mem_univ γ)).trans (bound i))

end
end XuGap.RatioWords
#print axioms XuGap.RatioWords.geometric
#print axioms XuGap.RatioWords.charge
#print axioms XuGap.RatioWords.individual
