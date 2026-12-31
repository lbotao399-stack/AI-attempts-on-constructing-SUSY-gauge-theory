import TargetProductPeriods.PeriodProducts

/-! Transfer a product estimate to each window without assuming convergence or specifying a continuum candidate. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

def RowWeight (c : SU2 → ℝ) (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ)
    (l : Fin k → Paper.Field) (b : TestSpace (Sites k)) : Prop :=
  ∃ p : ℕ, ∀ᶠ m in atTop, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
    ∀ ξ, ‖response c N a β Z l m n b ξ‖ ≤ B * weight p ξ

theorem RowWeight.sub {u v : TestSpace (Sites k)}
    (hu : RowWeight c N a β Z l u) (hv : RowWeight c N a β Z l v) :
    RowWeight c N a β Z l (u-v) := by
  obtain ⟨r,hr⟩ := hu
  obtain ⟨s,hs⟩ := hv
  refine ⟨max r s,?_⟩
  filter_upwards [hr,hs] with m hm hn
  obtain ⟨M,hM,h₁⟩ := hm
  obtain ⟨L,hL,h₂⟩ := hn
  refine ⟨M+L,add_nonneg hM hL,?_⟩
  filter_upwards [h₁,h₂] with n fn gn
  intro ξ
  rw [response_sub]
  exact sub_weight hM hL ξ (fn ξ) (gn ξ)

theorem ProductEstimates.built (H : ProductEstimates c N a β Z)
    (l : Fin k → Paper.Field) {b : TestSpace (Sites k)} (hb : Built b) :
    RowWeight c N a β Z l b := by
  induction hb with
  | zero => exact ⟨0,Eventually.of_forall (fun _ => ⟨0,le_rfl,Eventually.of_forall
      fun _ _ => by simp [response,latticeCorrelation]⟩)⟩
  | atom u hu =>
    obtain ⟨D,h,hi⟩ := hu
    unfold RowWeight
    simp only [response_tensor h hi]
    exact row_growth h (H k l D h) _ (modulated_box h hi) (modulated_growth h hi)
  | sub _ _ h₁ h₂ => exact h₁.sub h₂

end
end TargetReconstruction.UniformOrder
