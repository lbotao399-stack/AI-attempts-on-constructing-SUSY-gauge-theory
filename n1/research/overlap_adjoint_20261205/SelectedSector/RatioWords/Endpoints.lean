import RatioWords.Layers

/-! Counting a coincident pair twice gives the sum of the row and column, without a multiplicity relaxation. -/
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

omit [Fintype I] in
theorem pair (i j k : I) : endpointMult [i,j] k =
    (if i=k then 1 else 0) + (if j=k then 1 else 0) := by
  by_cases h : i=k <;> by_cases v : j=k <;> norm_num [endpointMult,h,v]

omit [Fintype G] [DecidableEq G] in
include lin in
theorem single (k : I) : (∑ i, endpointMult [i] k * p (.linear i)) ≤ L := by
  simpa [endpointMult,List.count_cons,ite_mul] using lin k

include g hs b c quad hP in
theorem double (k : I) (n : ℕ) :
    (∑ i, ∑ j, ∑ x : G, ∑ f : Fin n → G,
      endpointMult [i,j] k * p (.quadratic i j x (List.ofFn f))) ≤
      2 * P * (e^(n+1)*a) := by
  have v := both g hs b c loc k (n+1)
  calc
    _ ≤ ∑ i, ∑ j, endpointMult [i,j] k * (P * (E^(n+1)*A) (loc i) (loc j)) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [← layer]
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun f _ =>
        mul_le_mul_of_nonneg_left (quad i j x _) (endpointMult_nonneg _ _)
    _ = P*(∑ j, (E^(n+1)*A) (loc k) (loc j)) + P*(∑ i, (E^(n+1)*A) (loc i) (loc k)) := by
      simp only [pair,add_mul,Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        simp [ite_mul,Finset.mul_sum]
      simp [ite_mul,Finset.mul_sum]
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left v.1 hP,mul_le_mul_of_nonneg_left v.2 hP]

end
end XuGap.RatioWords
#print axioms XuGap.RatioWords.pair
#print axioms XuGap.RatioWords.single
#print axioms XuGap.RatioWords.double
