import LatticeBox
import FamilySign

/-! # Compact support discharges the coefficient hypothesis of family_sign -/
namespace Paper.Reflection
open Filter
open scoped Topology SchwartzMap
noncomputable section
variable {ι : Type*} [Fintype ι] {k : ι → ℕ}

theorem familyWeight_compact (f : ∀ i, (Fin (k i) → Space) → ℂ)
    (hc : ∀ i, Continuous (f i)) (hs : ∀ i, HasCompactSupport (f i)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (N : ℕ+) (a : ℝ), 0 < a → a ≤ 1 →
      ∑ x ∈ familySupport f a N, ‖familyWeight f a x‖ ≤ A := by
  choose B hB h using fun i => lattice_sum_compact (f i) (hc i) (hs i)
  exact ⟨∑ i, B i,Finset.sum_nonneg fun i _ => hB i,
    fun N a ha ha1 => familyWeight_sum f (B:=B) (fun i => h i N a ha ha1)⟩

theorem familyWeight_timeOrdered (f : ∀ i, 𝓢(Fin (k i) → Space,ℂ))
    (hf : ∀ i, TimeOrdered (f i)) (n : ℕ → ℕ+) (a : ℕ → ℝ)
    (ha : ∀ᶠ j in atTop, 0 < a j) (hz : Tendsto a atTop (𝓝 0)) :
    let g : ∀ i, (Fin (k i) → Space) → ℂ := fun i => f i
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ j in atTop,
      ∑ x ∈ familySupport g (a j) (n j), ‖familyWeight g (a j) x‖ ≤ A := by
  intro g
  obtain ⟨A,hA,h⟩ := familyWeight_compact g (fun i => (f i).continuous) (fun i => (hf i).1)
  refine ⟨A,hA,?_⟩
  filter_upwards [ha,hz.eventually (gt_mem_nhds zero_lt_one)] with j hj hu
  exact h (n j) (a j) hj hu.le

end
end Paper.Reflection
