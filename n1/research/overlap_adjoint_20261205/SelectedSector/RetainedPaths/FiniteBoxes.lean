import RetainedPaths.Resolution

/-! Cofinal finite sets for the signed table. A common truncation is used at every appearance of an occurrence, with no independence of distinct fields. -/
namespace XuGap.RetainedPaths
noncomputable section
open scoped BigOperators
open SignedRows
open ActualWickOrderedRecords851 ActualWickRecordCoverage851
  ActualWickLiteralPathExpansion851 ActualWickTablePolynomial851
variable {n : ℕ} {Y : Type} {K : Fin n → Type}
variable (a : ∀ i : Fin n, Y → K i → ℂ) (c : ∀ i j : Fin n, K i → K j → ℂ)

open Filter

theorem label_limit (i : Fin n) :
    Tendsto (fun u : ∀ i, Finset (K i) => u i) atTop atTop := by
  classical
  apply tendsto_atTop.2
  intro s
  filter_upwards [eventually_ge_atTop (Function.update (fun i => (∅ : Finset (K i))) i s)] with u hu
  simpa only [Function.update_self] using hu i

theorem two_limit (i j : Fin n) :
    Tendsto (fun u : ∀ i, Finset (K i) => u i ×ˢ u j) atTop atTop := by
  classical
  apply tendsto_atTop.2
  intro s
  filter_upwards [(label_limit i).eventually (eventually_ge_atTop (s.image Prod.fst)),
    (label_limit j).eventually (eventually_ge_atTop (s.image Prod.snd))] with u hi hj
  exact Finset.subset_product.trans (Finset.product_subset_product hi hj)

theorem all_limit :
    Tendsto (fun u : ∀ i, Finset (K i) => Fintype.piFinset u) atTop atTop := by
  classical
  apply tendsto_atTop.2
  intro s
  filter_upwards [eventually_ge_atTop (fun i => s.image fun τ => τ i)] with u hu
  exact fun τ ht => Fintype.mem_piFinset.mpr fun i =>
    hu i (Finset.mem_image.mpr ⟨τ,ht,rfl⟩)

theorem sum_labels (f : (∀ i, K i) → ℂ) (u : ∀ i, Finset (K i)) :
    ∑ τ ∈ Fintype.piFinset u, f τ = ∑ τ : ∀ i, ↥(u i), f (fun i => (τ i).val) := by
  symm
  refine Finset.sum_bij (fun τ _ i => (τ i).val) ?_ ?_ ?_ ?_
  · exact fun τ _ => Fintype.mem_piFinset.mpr (fun i => (τ i).property)
  · intro τ _ σ _ he
    exact funext fun i => Subtype.ext (congrFun he i)
  · intro τ ht
    exact ⟨fun i => ⟨τ i,Fintype.mem_piFinset.mp ht i⟩,Finset.mem_univ _,rfl⟩
  · intro τ _
    rfl

theorem box_table [LinearOrder Y] (O : Fin n → List Y) (u : ∀ i, Finset (K i))
    (hu : ∀ i, (u i).Nonempty) (y : Finset Y) :
    (∑ τ ∈ Fintype.piFinset u, actualTableRead O (pickOpen a τ)
      (pickPair c τ) (List.finRange n) y) =
    actualTableRead O (fun i l => ∑ p ∈ u i, a i l p)
      (fun i j => ∑ p ∈ u i ×ˢ u j, c i j p.1 p.2) (List.finRange n) y := by
  letI : ∀ i, Nonempty ↥(u i) := fun i => (hu i).to_subtype
  rw [sum_labels]
  have eq := resolve_table (fun i l (t : ↥(u i)) => a i l t.val)
    (fun i j (p : ↥(u i)) (t : ↥(u j)) => c i j p.val t.val) O y
  have reduce (i : Fin n) (f : K i → ℂ) : (∑ k : ↥(u i), f k.val) = ∑ k ∈ u i, f k :=
    (u i).sum_attach f
  have red (i j : Fin n) :
      (∑ p : ↥(u i), ∑ k ∈ u j, c i j p.val k) = ∑ p ∈ u i, ∑ k ∈ u j, c i j p k :=
    reduce i (fun p => ∑ k ∈ u j, c i j p k)
  simp only [reduce,red] at eq
  simp only [Finset.sum_product]
  exact eq

end
end XuGap.RetainedPaths
#print axioms XuGap.RetainedPaths.label_limit
#print axioms XuGap.RetainedPaths.two_limit
#print axioms XuGap.RetainedPaths.all_limit
#print axioms XuGap.RetainedPaths.sum_labels
#print axioms XuGap.RetainedPaths.box_table
