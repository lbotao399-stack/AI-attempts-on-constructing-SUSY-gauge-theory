import TargetThinGluino.Metric
import TargetThinGluino.Wrapped

/-! A nonzero wrapped test admits an actual lifted support point. Subtracting a suitable period realizes the lattice difference for both seam parities. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetReconstruction
open scoped SchwartzMap
def winding (l : Fin 4 → ℤ) : Space := WithLp.toLp 2 fun μ => (l μ : ℝ)

theorem lifted {d : ℝ} {f : Test} {b : Bool} {x : Space}
    (h : wrapped d b f x ≠ 0) : ∃ l, x + d • winding l ∈ tsupport f := by
  by_contra! hn
  apply h
  unfold wrapped
  refine (tsum_congr (g := fun _ => (0:ℂ)) ?_).trans tsum_zero
  intro l
  split
  · by_contra hne
    exact hn l (subset_tsupport _ hne)
  · rfl

theorem match_lifts (d : ℝ) (x y : Lattice N) (u v : Fin 4 → ℤ) :
    ∃ l, (position (d/N) x + d • winding u) - (position (d/N) y + d • winding v) -
      d • winding l = position (d/N) (x-y) := by
  have hm (μ : Fin 4) : (N.val : ℤ) ∣
      (x μ).valMinAbs - (y μ).valMinAbs - ((x-y) μ).valMinAbs := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [Pi.sub_apply]
  choose k hk using hm
  refine ⟨fun μ => k μ + u μ - v μ, ?_⟩
  ext μ
  have h : ((x μ).valMinAbs : ℝ) - ((y μ).valMinAbs : ℝ) -
      (((x-y) μ).valMinAbs : ℝ) = (N:ℝ) * (k μ : ℝ) := by exact_mod_cast hk μ
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, position, winding,
    WithLp.ofLp_toLp, smul_eq_mul, Int.cast_sub, Int.cast_add]
  have hd : d / (N:ℝ) * (N:ℝ) = d := div_mul_cancel₀ _ (by positivity)
  linear_combination (d/(N:ℝ)) * h + (k μ : ℝ) * hd

end
end TargetThinGluino

#print axioms TargetThinGluino.winding
#print axioms TargetThinGluino.lifted
#print axioms TargetThinGluino.match_lifts
