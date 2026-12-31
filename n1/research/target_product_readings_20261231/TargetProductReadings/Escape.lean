import TargetProductReadings.Covering
import TargetProductReadings.SimpleData

/-! All centered lattice samples see exactly the original compact tests once the physical period is large. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {R : ℕ → Regulator} {k : ℕ} {l : Fin k → Paper.Field}

def lengthOf (r : Regulator) : ℝ := (r.size : ℝ)*r.mesh

theorem Admissible.escape (h : Admissible c R) {f : Space → ℂ} (hf : HasCompactSupport f)
    (l : Paper.Field) :
    ∀ᶠ n in atTop, ∀ x : Lattice (R n).size,
      coverRead (lengthOf (R n)) l f (position (R n).mesh x) = f (position (R n).mesh x) := by
  obtain ⟨B,hB⟩ := (show IsCompact (tsupport f) from hf).isBounded.exists_norm_le
  filter_upwards [h.period.eventually_gt_atTop (2*B)] with n hn
  exact fun x => one_copy (R n).positive l f x (fun y hy => (hB y hy).trans_lt (by linarith))

end
end TargetReconstruction.UniformOrder
