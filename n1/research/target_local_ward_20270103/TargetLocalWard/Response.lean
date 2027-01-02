import TargetLocalWard.Quadratic
import TargetLocalWard.Descent

/-! The short scalar in the deterministic comparison. Uniform costs on the unit ball involve the old second derivative only at zero and three to six only at reachable points. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper
variable {N : ℕ+} {ρ : Chart N}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {P : Set (Edge N)} {f : GaugeField N → Y}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem response (h : PatchLaw ρ P f) (hl : Lifted P) (h0 : f 1 = 0)
    {T : E →L[ℝ] Frame N} (hd : ∀ z, ‖z‖ ≤ 1 → ContDiffAt ℝ 6 (readField ρ f) (T z))
    {r s M : ℝ} (ht : ‖T‖ ≤ r) (hr : r ≤ 1) (hs : 0 ≤ s) (ho : Oscillation P T s)
    (h2 : ‖hess (readField ρ f)‖ ≤ M)
    (hh : ∀ k : ℕ, 3 ≤ k → k ≤ 6 → ∀ z, ‖z‖ ≤ 1 →
      ‖iteratedFDeriv ℝ k (readField ρ f) (T z)‖ ≤ M)
    {k : ℕ} (hk : k ≤ 6) (z : E) (hz : ‖z‖ ≤ 1) :
    ‖iteratedFDeriv ℝ k (readField ρ f ∘ T) z‖ ≤ M * r ^ 3 + M * s ^ 2 := by
  have dm : ContDiffAt ℝ 6 (readField ρ f) 0 := by simpa using hd 0 (by simp)
  have m0 : 0 ≤ M := (norm_nonneg (hess (readField ρ f))).trans h2
  have high (i : ℕ) (h3 : 3 ≤ i) (hi : i ≤ 6) (u : E) (hu : ‖u‖ ≤ 1) :=
    through_six T (hd u hu) hi h3 (hh i h3 hi u hu) ht hr
  rcases le_or_gt 3 k with h3|hlow
  · exact (high k h3 hk z hz).trans (le_add_of_nonneg_right (by positivity))
  have hp := (quadratic h hl dm hs ho).trans
    (mul_le_mul_of_nonneg_right h2 (sq_nonneg s))
  refine down_to_zero (fun x hx => (hd x hx).comp x T.contDiff.contDiffAt)
    ?_ (zero_slope h dm T) hp (high 3 le_rfl (by decide)) (by omega) z hz
  simpa only [Function.comp_apply,map_zero,readField,ρ.at_zero] using h0

theorem physical_scale {C L M : ℝ} (hL : 1 ≤ L) (hm : 0 ≤ M) :
    M * (C / L) ^ 3 + M * (C / L ^ 2) ^ 2 ≤ (C ^ 3 + C ^ 2) * M / L ^ 3 := by
  have hp : 0 < L := by linarith
  field_simp
  nlinarith [mul_nonneg (mul_nonneg hm (sq_nonneg C)) (sub_nonneg.mpr hL)]

end
end TargetLocalWard

#print axioms TargetLocalWard.response
#print axioms TargetLocalWard.physical_scale
