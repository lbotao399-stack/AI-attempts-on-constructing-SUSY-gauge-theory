import Paper.Step24
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A single fixed smooth trace cutoff which is flat on a smaller collar.
The radius can also be chosen below the index threshold in Step 11. -/
namespace Paper.ConnectedCutoff
open Matrix Complex
open scoped ContDiff Matrix.Norms.L2Operator

theorem plateau_exists {δ : ℝ} (hδ : 0 < δ) (hs : δ ≤ 1/1000) :
    ∃ c : SU2 → ℝ, IsCutoff c ∧ (∀ g, c g ≠ 0 → size g ≤ δ) ∧
      ∀ g, size g ≤ δ/2 → c g = 1 := by
  let k := fun z : ℝ => Real.smoothTransition (2 - 2 * (2 - z) / δ^2)
  have hk : ContDiff ℝ ∞ k :=
    (Real.smoothTransition.contDiff (n:=⊤)).comp
      (contDiff_const.sub ((contDiff_const.mul (contDiff_const.sub contDiff_id)).div_const _))
  have htrace (g : SU2) : size g ^ 2 = 2 - (trace g.val).re := by
    have b : ∀ i, ‖g.val i i‖ ≤ 1 := fun i =>
      entry_norm_bound_of_unitary (mem_specialUnitaryGroup_iff.mp g.property).1 i i
    have h : (trace g.val).re ≤ 2 := by
      rw [trace_fin_two,add_re]
      linarith [(re_le_norm (g.val 0 0)).trans (b 0),(re_le_norm (g.val 1 1)).trans (b 1)]
    exact (size_trace g).trans (abs_of_nonneg (sub_nonneg.mpr h))
  have sup (g : SU2) (hn : k (trace g.val).re ≠ 0) : size g ≤ δ := by
    have p : 0 < 2 - 2 * (2 - (trace g.val).re) / δ^2 :=
      lt_of_not_ge fun h => hn (Real.smoothTransition.zero_of_nonpos h)
    have q := (div_lt_iff₀ (sq_pos_of_pos hδ)).mp (sub_pos.mp p)
    nlinarith [htrace g]
  have flat (g : SU2) (hg : size g ≤ δ/2) : k (trace g.val).re = 1 := by
    apply Real.smoothTransition.one_of_one_le
    suffices 2 * (2 - (trace g.val).re) / δ^2 ≤ 1 by linarith
    apply (div_le_iff₀ (sq_pos_of_pos hδ)).mpr
    have a : 0 ≤ size g := norm_nonneg _
    nlinarith [htrace g,sq_le_sq' (show -(δ/2) ≤ size g by linarith) hg]
  have v := flat 1 (by simp [size]; positivity)
  exact ⟨fun g => k (trace g.val).re,
    ⟨⟨k,hk,fun _ => rfl⟩,fun g => Real.smoothTransition.nonneg _,v.symm ▸ one_pos,
      fun g h => (sup g h).trans hs⟩,sup,flat⟩

end Paper.ConnectedCutoff
