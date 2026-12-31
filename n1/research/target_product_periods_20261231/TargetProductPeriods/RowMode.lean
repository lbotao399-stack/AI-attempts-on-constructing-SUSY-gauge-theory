import TargetProductPeriods.NormForm

/-! The inner estimates can have an arbitrarily large constant on each outer row. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {k : ℕ} {D : Box k} {A : ArrayForm (Sites k)} {s : Fin k → Orders}

theorem row_growth {E : Type} [NormedAddCommGroup E]
    (h : Separated D) (hP : ProductOrder A D)
    (u : E → Factors k) (hi : ∀ ξ, InBox (u ξ) D)
    (hg : ∀ i s, Grows (fun ξ => gauge s (u ξ i))) :
    ∃ p : ℕ, ∀ᶠ m in atTop, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      ∀ ξ, ‖rowSamples A m (u ξ) n‖ ≤ B * weight p ξ := by
  obtain ⟨s,hs⟩ := hP
  obtain ⟨a,ga,ha,hunit⟩ := common_factor hg s (r := fun _ => 1) (fun _ => one_pos)
  obtain ⟨L,p,hL,hp⟩ := ga.pow (fun ξ => (ha ξ).le) k
  refine ⟨p,?_⟩
  filter_upwards [hs] with m hm
  obtain ⟨B,hB,H⟩ := hm
  refine ⟨B*L,mul_nonneg hB hL,?_⟩
  filter_upwards [H] with n hn
  intro ξ
  have hz := hn _ (unit_scale h (hi ξ) (ha ξ))
  have h₁ : ∏ i, gauge (s i) (((a ξ:ℂ)⁻¹ • u ξ) i) ≤ 1 :=
    Finset.prod_le_one (fun _ _ => apply_nonneg _ _) (fun i _ => (hunit ξ i).le)
  have hx := norm_down (ha ξ) (hz.trans (mul_le_of_le_one_right hB h₁))
  rw [mul_assoc,mul_comm B]
  exact hx.trans (mul_le_mul_of_nonneg_right (hp ξ) hB)

end
end TargetReconstruction.UniformOrder
