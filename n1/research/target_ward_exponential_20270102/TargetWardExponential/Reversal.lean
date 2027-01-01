import TargetWardExponential.Separated

/-! Reflection reverses the order of the active positions. The reflected block precedes the original one, with no ordering imposed on spacetime coordinates. -/

namespace TargetWardExponential
noncomputable section
open Finset TargetGradedClusters
open scoped ComplexConjugate
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
variable {R D s t a b : Finset J} {θ : J ↪ J} {u F Z : Table J}
structure Mirror (θ : J ↪ J) (R : Finset J) : Prop where
  grade : ∀ i ∈ R, p (θ i) = p i
  reverse : ∀ i ∈ R, ∀ j ∈ R, θ j < θ i ↔ i < j
  front : ∀ i ∈ R, ∀ j ∈ R, θ i < j

omit [LinearOrder J] in
def Reflected (θ : J ↪ J) (R : Finset J) (u : Table J) : Prop :=
  ∀ s ⊆ R, u (s.map θ) = conj (u s)

theorem mirror_disjoint (w : Mirror p θ R) (h : s ⊆ R) (k : t ⊆ R) :
    Disjoint (s.map θ) t := by
  rw [disjoint_left]
  intro i g v
  obtain ⟨j,l,rfl⟩ := mem_map.mp g
  exact lt_irrefl _ (w.front _ (h l) _ (k v))

theorem precedes (w : Mirror p θ R) (h : s ⊆ R) (k : t ⊆ R) :
    shuffle p (s.map θ) t = 1 := by
  unfold shuffle
  rw [prod_map]
  refine prod_eq_one fun i l => prod_eq_one fun j r => ?_
  simp [TargetGradedClusters.swap,(w.front _ (h l) _ (k r)).not_gt]

theorem reflected_shuffle (w : Mirror p θ R) (h : s ⊆ R) (k : t ⊆ R) :
    shuffle p (s.map θ) (t.map θ) = shuffle p t s := by
  unfold shuffle
  rw [prod_map,prod_comm]
  simp only [prod_map]
  refine prod_congr rfl fun j r => prod_congr rfl fun i l => ?_
  simp only [TargetGradedClusters.swap,phase,w.reverse _ (h l) _ (k r),
    w.grade _ (h l),w.grade _ (k r)]
  cases p i <;> cases p j <;> simp

theorem real_shuffle (s t : Finset J) : conj (shuffle p s t) = shuffle p s t := by
  simp [shuffle,TargetGradedClusters.swap,phase,apply_ite (starRingEnd ℂ)]

omit [LinearOrder J] in
theorem map_sum_words (s : Finset J) (θ : J ↪ J) (f : Table J) :
    ∑ a ∈ (s.map θ).powerset, f a = ∑ a ∈ s.powerset, f (a.map θ) := by
  symm
  refine sum_bij (fun a _ => a.map θ) ?_ (fun _ _ _ _ z => map_injective θ z) ?_
    (fun _ _ => rfl)
  · exact fun _ h => mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp h))
  intro b k
  obtain ⟨a,r,g⟩ := subset_map_iff.mp (mem_powerset.mp k)
  exact ⟨a,mem_powerset.mpr r,g.symm⟩

end
end TargetWardExponential

#print axioms TargetWardExponential.Mirror
#print axioms TargetWardExponential.Reflected
#print axioms TargetWardExponential.mirror_disjoint
#print axioms TargetWardExponential.precedes
#print axioms TargetWardExponential.reflected_shuffle
#print axioms TargetWardExponential.real_shuffle
#print axioms TargetWardExponential.map_sum_words
