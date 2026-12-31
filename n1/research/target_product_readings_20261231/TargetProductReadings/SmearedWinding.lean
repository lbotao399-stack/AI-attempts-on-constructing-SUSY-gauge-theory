import TargetProductReadings.Images
import TargetProductReadings.Translate
import TargetProductReadings.Expand
import TargetProductReadings.Escape

/-! Covered and unwrapped products agree exactly on every sufficiently large fundamental domain. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {R : ℕ → Regulator} {k : ℕ} {l : Fin k → Paper.Field}

def covered (d : ℝ) (l : Fin k → Paper.Field) (f : Fin k → Space → ℂ) :
    Fin k → Space → ℂ :=
  fun i => coverRead d (l i) (f i)

theorem Admissible.unchanged (h : Admissible c R) (l : Fin k → Paper.Field)
    {f : Fin k → Space → ℂ} (hf : ∀ i, HasCompactSupport (f i)) :
    ∀ᶠ n in atTop, insertions (N := (R n).size) (R n).mesh (R n).Z l
      (covered (lengthOf (R n)) l f) =
        insertions (N := (R n).size) (R n).mesh (R n).Z l f := by
  have hc : ∀ᶠ n in atTop, ∀ i, ∀ x : Lattice (R n).size,
      covered (lengthOf (R n)) l f i (position (R n).mesh x) =
        f i (position (R n).mesh x) :=
    eventually_all.mpr fun i => h.escape (hf i) (l i)
  filter_upwards [hc] with n hn
  funext U
  simp only [insertions,smear,hn]

theorem covered_moved (d : ℝ) (a : ℝ) {N : ℕ+} (Z : Matrix Paper.Field Paper.Field ℂ)
    (l : Fin k → Paper.Field) (f : Fin k → Space → ℂ) (m : Fin k → Winding)
    (U : GaugeField (N*2)) :
    insertions (N := N) a Z l (covered d l (fun i y => f i (moveBy d (m i) y))) U =
      (∏ i, paritySign (l i) (m i)) • insertions (N := N) a Z l (covered d l f) U := by
  unfold insertions
  rw [← scalar_slots]
  congr 2
  funext i
  unfold smear
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [covered,shift_read,smul_smul]
  congr 1
  ring

end
end TargetReconstruction.UniformOrder
