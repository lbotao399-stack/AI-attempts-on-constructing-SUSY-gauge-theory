import ConnectedGas.Torus

/-! A connected occurrence graph glues its native minimizing covers. Vertices may carry the same support repeatedly. -/
namespace XuGap.ConnectedGas
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851
variable {m : ℕ} [NeZero m] {I : Type} (A : I → Finset (Site m)) (s : Site m)
    (b : ℕ) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) {R : ℝ}
    (budget : ∀ s (K : Finset I), (∀ i ∈ K, s ∈ A i) →
      ∑ i ∈ K, p i * Real.exp (coverNumber b (A i)) ≤ R)

open PhysicalKeys
variable {n : ℕ} (w : Fin n → I) (conn : connected A s w)

include conn in
omit [NeZero m] in
theorem move (P : Fin n → Prop)
    (step : ∀ i j, ¬Disjoint (A (w i)) (A (w j)) → P i → P j) (i j : Fin n) (h : P i) : P j := by
  have edge : Relation.EqvGen (touch (A ∘ w)) i j :=
    (same_component _ _ _).mp (conn.2 i j)
  suffices P i ↔ P j from this.mp h
  clear h
  induction edge with
  | rel i j r => exact ⟨step i j r,step j i fun d => r d.symm⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

include conn in
theorem joined_regions (K : Fin n → Finset (Site m))
    (glue : ∀ i, joins (K i)) (sub : ∀ i, A (w i) ⊆ K i) :
    joins (Finset.univ.biUnion K) := by
  intro P step x hx y hy px
  have all (i : Fin n) : K i ⊆ Finset.univ.biUnion K :=
    Finset.subset_biUnion_of_mem K (Finset.mem_univ i)
  have link (i) := glue i P fun u hu v hv => step u (all i hu) v (all i hv)
  obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨j,_,g⟩ := Finset.mem_biUnion.mp hy
  have reach (u v : Fin n) (e : ¬Disjoint (A (w u)) (A (w v)))
      (r : ∀ z ∈ K u, P z) : ∀ z ∈ K v, P z := by
    obtain ⟨z,hu,hv⟩ := Finset.not_disjoint_iff.mp e
    exact fun t ht => link v z (sub v hv) t ht (r z (sub u hu))
  exact move A s w conn (fun u => ∀ z ∈ K u, P z) reach i j
    (fun z hz => link i x h z hz px) y g

def carrier := Finset.univ.biUnion (A ∘ w)

include conn in
theorem cover_join :
    coverNumber b (carrier A w) ≤ ∑ i, coverNumber b (A (w i)) := by
  choose K hk sub size using fun i => realize b (A (w i))
  have eq : region b (Finset.univ.biUnion K) = Finset.univ.biUnion (fun i => region b (K i)) := by
    rw [region,Finset.biUnion_biUnion]
    rfl
  have ok : joins (region b (Finset.univ.biUnion K)) := by
    rw [eq]
    exact joined_regions A s w conn _ hk sub
  have cov : carrier A w ⊆ region b (Finset.univ.biUnion K) := by
    rw [eq]
    exact Finset.biUnion_mono fun i _ => sub i
  refine (pay_cover ok cov).trans (Finset.card_biUnion_le.trans ?_)
  exact (Finset.sum_congr rfl fun i _ => size i).le

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.move
#print axioms XuGap.ConnectedGas.joined_regions
#print axioms XuGap.ConnectedGas.carrier
#print axioms XuGap.ConnectedGas.cover_join
