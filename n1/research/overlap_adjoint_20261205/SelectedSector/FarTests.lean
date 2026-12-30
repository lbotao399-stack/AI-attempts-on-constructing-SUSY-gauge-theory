import SelectedSector.Read

/-! No diagonal estimate uniform in the collision scale is needed.
The translation average is taken last at each fixed pair. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000



def FarTests (x : ℕ → ℕ → ℕ → ℂ) (f : ℂ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, ∃ k, ∃ᶠ m in atTop, f (x n k m) < ε

theorem FarTests.bound {x : ℕ → ℕ → ℕ → ℂ} {f : ℂ → ℝ} {y : ℕ → ℂ} {z : ℂ}
    (h : FarTests x f) (c : Continuous f)
    (hm : ∀ n k, Tendsto (x n k) atTop (𝓝 (y n))) (hn : Tendsto y atTop (𝓝 z)) :
    f z ≤ 0 := by
  by_contra! he
  have ht := ((c.tendsto _).comp hn).eventually (lt_mem_nhds (half_lt_self he))
  obtain ⟨n,⟨k,hk⟩,hy⟩ := ((h _ (half_pos he)).and_eventually ht).exists
  have hv := ((c.tendsto _).comp (hm n k)).eventually (lt_mem_nhds hy)
  obtain ⟨m,h₁,h₂⟩ := (hk.and_eventually hv).exists
  exact (not_lt_of_ge h₂.le) h₁

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem two_four {x y : H} {c : ℂ}
    (h : ⟪x,y - c • x⟫_ℂ = 0) (e : (⟪y,y - c • x⟫_ℂ).re ≤ 0) :
    y = c • x := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have h₀ : ‖y - c • x‖^2 ≤ 0 := by
    rw [←inner_self_eq_norm_sq (𝕜:=ℂ),inner_sub_left,inner_smul_left,h,mul_zero,sub_zero]
    exact e
  exact sq_eq_zero_iff.mp (le_antisymm h₀ (sq_nonneg _))

#print axioms XuGap.SelectedSector.FarTests
#print axioms XuGap.SelectedSector.FarTests.bound
#print axioms XuGap.SelectedSector.two_four
end XuGap.SelectedSector
