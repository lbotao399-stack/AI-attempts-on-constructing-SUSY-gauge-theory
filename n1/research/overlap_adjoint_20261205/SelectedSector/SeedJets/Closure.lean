import SeedBudget.Actual

/-! A local value bound only on the nonzero set controls all derivatives on its closure. Off the closure the full function vanishes as a germ. -/
namespace XuGap.SeedJets
noncomputable section
open scoped BigOperators

open Filter Topology MeasureTheory WickJets KernelJets
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ} {u : E} {D L B : ℝ}

theorem extend {a : ℂ} {f : E → ℂ} {P : E → ℝ}
    (p : priced N u D B f) (hd : 0 ≤ D) (hb : 0 ≤ B)
    (hp : 0 ≤ P u) (hc : ContinuousAt P u)
    (support : ∀ᶠ x in 𝓝 u, a*f x ≠ 0 → ‖a‖ ≤ P x) :
    priced N u D (P u * B) (fun x => a*f x) := by
  by_cases h : ‖a‖ ≤ P u
  · have h0 := (constant N u a).enlarge le_rfl le_rfl (norm_nonneg _) h
    simpa only [zero_add] using h0.mul p
  have vanish : (fun x => a*f x) =ᶠ[𝓝 u] (fun _ => (0:ℂ)) := by
    filter_upwards [support,hc.eventually (gt_mem_nhds (lt_of_not_ge h))] with x hs hx
    exact by_contra fun e => (not_le_of_gt hx) (hs e)
  refine ⟨contDiff_const.mul p.1,fun k hk => ?_⟩
  rw [(vanish.iteratedFDeriv ℝ k).self_of_nhds]
  exact ((constant N u (0:ℂ)).enlarge le_rfl hd (norm_nonneg _)
    (show ‖(0:ℂ)‖ ≤ P u * B by simpa only [norm_zero] using mul_nonneg hp hb)).2 k hk

end
end XuGap.SeedJets
#print axioms XuGap.SeedJets.extend
