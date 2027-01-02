import ConnectedGas.Decorated
import InteriorJets.Multiplicity

/-! Each coefficient costs one old cover unit and each signed slot costs one attached chain unit. In particular the two counts add within the original span. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open SignedRows RetainedPaths GroupedPaths
variable {Ω X I Y : Type} {N n k : ℕ} {α s q h : ℝ}

open PhysicalKeys OccupiedCover ConnectedGas ActualNativeFaceSelectorBall851
variable {m l b : ℕ} [NeZero m] [NeZero l]
    (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    {d : I → ℕ} (key : ∀ i, Fin (d i) ↪ Fin N)
    (old : I → Finset (Site (l*m))) (base : ∀ i, (old i).Nonempty)
    (G : letter A C k → chains (l*m))
    (t : Fin n → PhysicalKeys.roster A C k key s q h)

include base in
theorem count (b : ℕ) :
    n + (concatenate A C k key t).length ≤
      ∑ i, ConnectedGas.size A C k key old b G (t i) := by
  have eq : (concatenate A C k key t).length = ∑ i, d (t i).1 := by
    simp only [concatenate,List.length_flatMap,List.finRange,List.map_ofFn,List.sum_ofFn,
      Function.comp_apply,letters,word_length]
  rw [eq]
  conv_lhs => lhs; rw [show n = ∑ _ : Fin n, 1 by simp]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Nat.add_le_add (InteriorJets.positive_cover b _ (base (t i).1)) ?_
  have h : ∀ j, 1 ≤ (paths A C k key G (t i) j).size := by
    intro j
    unfold chains.size
    omega
  exact (show d (t i).1 = ∑ _ : Fin (d (t i).1), 1 by simp).trans_le
    (Finset.sum_le_sum fun j _ => h j)

include base in
theorem total_rate (b p : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    let s₀ := (∑ i, (ConnectedGas.size A C k key old b G (t i):ℝ))
    n*(r*(s₀+1)^p) + (concatenate A C k key t).length*(r*(s₀+1)^p) ≤ r*(s₀+1)^(p+1) := by
  intro s₀
  have hs : 0 ≤ s₀ := by unfold s₀; positivity
  have size : (n:ℝ) + (concatenate A C k key t).length ≤ s₀ := by
    unfold s₀
    exact_mod_cast count A C k key old base G t b
  rw [← add_mul,pow_succ,← mul_assoc r,mul_comm _ (r*(s₀+1)^p)]
  exact mul_le_mul_of_nonneg_left (size.trans (le_add_of_nonneg_right zero_le_one)) (by positivity)

end
end XuGap.WickJets
#print axioms XuGap.WickJets.count
#print axioms XuGap.WickJets.total_rate
