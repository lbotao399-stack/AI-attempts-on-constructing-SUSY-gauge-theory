import PairedWords.PowerSeries

/-! Absolute packing bounds for any common restricted family of subsets. Every allowed subset comes with its own order of multiplication. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
variable {A I : Type} [NormedRing A] {a b c d ε : ℝ} {x y u v : A}

def packing (F : Finset (Finset I)) (l : Finset I → List I) (x : I → A) :=
  ∑ s ∈ F, ((l s).map x).prod

def weightSum (F : Finset (Finset I)) (b : I → ℝ) :=
  ∑ s ∈ F, ∏ i ∈ s, b i

theorem weightSum_bound [Fintype I] (F : Finset (Finset I)) {b : I → ℝ}
    (hb : ∀ i, 0 ≤ b i) : weightSum F b ≤ Real.exp (∑ i, b i) := by
  classical
  have hs : F ⊆ (Finset.univ : Finset I).powerset :=
    fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _)
  unfold weightSum
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun s _ _ => Finset.prod_nonneg (fun i _ => hb i)))
  rw [← Finset.prod_one_add,Real.exp_sum]
  exact Finset.prod_le_prod (fun i _ => add_nonneg zero_le_one (hb i))
    (fun i _ => by simpa only [add_comm] using Real.add_one_le_exp (b i))

theorem charged_packing {f g : I → A} {a b : I → ℝ}
    (h : ∀ i, Charge ε (a i) (b i) (f i) (g i))
    (he : 0 ≤ ε) (h₁ : ‖(1 : A)‖ ≤ 1) (F : Finset (Finset I))
    {l : Finset I → List I} (hl : ∀ s, (l s).Perm s.toList) :
    Charge ε (weightSum F a) (weightSum F b) (packing F l f) (packing F l g) := by
  unfold weightSum packing
  apply charge_total _ F
  intro s
  have hprod (u : I → ℝ) : ((l s).map u).prod = ∏ i ∈ s, u i := by
    classical
    rw [((hl s).map u).prod_eq,← List.prod_toFinset u s.nodup_toList,Finset.toList_toFinset]
  rw [← hprod,← hprod]
  exact Charge.list h he h₁ (l s)

#print axioms PairedWords.packing
#print axioms PairedWords.weightSum
#print axioms PairedWords.weightSum_bound
#print axioms PairedWords.charged_packing

end PairedWords
end
