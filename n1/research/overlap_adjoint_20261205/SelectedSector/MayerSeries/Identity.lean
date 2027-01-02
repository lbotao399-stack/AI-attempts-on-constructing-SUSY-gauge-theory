import MayerSeries.Roster

/-! Take the finite powersets cofinally. The unsigned majorant already controls the entire unordered series. -/
namespace XuGap.MayerSeries
noncomputable section
open scoped BigOperators

open Step17Source.Occupied.Marked Filter Topology

theorem powersets {X : Type} : Tendsto (Finset.powerset (α:=X)) atTop atTop :=
  tendsto_atTop_finset_of_monotone (fun _ _ h => Finset.powerset_mono.mpr h)
    (fun t => ⟨t,Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩)

theorem expansion {X : Type} {f : X → ℂ} (s : Summable f)
    (h : Summable (fun q => Complex.exp (f q) - 1)) :
    HasSum (fun t : Finset X => ∏ q ∈ t, (Complex.exp (f q) - 1)) (Complex.exp (∑' q, f q)) := by
  have a := (products h).hasSum
  have b := a.comp powersets
  have c : Tendsto (fun t : Finset X => ∏ q ∈ t, Complex.exp (f q)) atTop
      (𝓝 (Complex.exp (∑' q, f q))) := s.hasSum.cexp
  simp only [Function.comp_def,← Finset.prod_add_one,sub_add_cancel] at b
  exact (tendsto_nhds_unique b c) ▸ a

theorem layers {G I : Type} [Fintype I] [Fintype G] {f : RatioLabel G I → ℂ}
    (s : Summable f) :
    (∑' q, f q) = (∑ i, f (.linear i)) +
      ∑' n : ℕ, ∑ i, ∑ k, ∑ x, ∑ v : Fin n → G, f (.quadratic i k x (List.ofFn v)) := by
  have a := roster.summable_iff.mpr s
  have b := a.comp_injective Sum.inr_injective
  rw [← roster.tsum_eq f]
  refine (Summable.tsum_sum (a.comp_injective Sum.inl_injective) b).trans ?_
  congr 1
  · exact tsum_fintype _
  refine b.tsum_sigma.trans ?_
  apply tsum_congr
  intro n
  simp only [tsum_fintype,Fintype.sum_prod_type]
  rfl

end
end XuGap.MayerSeries
#print axioms XuGap.MayerSeries.powersets
#print axioms XuGap.MayerSeries.expansion
#print axioms XuGap.MayerSeries.layers
