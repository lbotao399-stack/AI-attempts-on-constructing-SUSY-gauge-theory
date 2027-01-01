import ChargeLimit.Bulk.Resample

/-! A triangular list of observables with Haar pivots factors exactly. Equal ranks are allowed when the pivots do not interact. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Haar (Links law Edge)
variable {E I R : Type} [Fintype E] [LinearOrder R] {p : E} {f : Links E → ℝ}
  {s : Finset I} {h : I → R} {m : ℝ} {F : I → Links E → ℝ} {a : I → E}

lemma peel (a : I → E) (h : I → R)
    (hc : ∀ i ∈ s, Continuous (F i))
    (hm : ∀ i ∈ s, ∀ U, (∫ g, F i (changeAt (a i) g U) ∂haar) = m)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → h i ≤ h j →
      ∀ U g, F j (changeAt (a i) g U) = F j U) :
    (∫ U, ∏ i ∈ s, F i U ∂law E) = m^s.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hne
    · simp
    obtain ⟨i,hi,hl⟩ := s.exists_min_image h hne
    have he := Finset.erase_subset i s
    have ht := ih _ (Finset.erase_ssubset hi)
      (fun j hj => hc j (he hj))
      (fun j hj => hm j (he hj))
      (fun j hj k hk => hs j (he hj) k (he hk))
    have hw (U : Links E) (g : SU2) :
        (∏ j ∈ s, F j (changeAt (a i) g U)) =
          F i (changeAt (a i) g U) * ∏ j ∈ s.erase i, F j U := by
      rw [← Finset.mul_prod_erase _ _ hi]
      congr 1
      exact Finset.prod_congr rfl fun j hj => hs i hi j (he hj)
        (Finset.mem_erase.mp hj).1.symm (hl j (he hj)) U g
    rw [resample (a i) (continuous_finsetProd s hc)]
    simp_rw [hw,integral_mul_const,hm i hi]
    rw [integral_const_mul,ht,← pow_succ',Finset.card_erase_add_one hi]

end ChargeLimit.Bulk
