import TargetUniformOrder.Packets
import TargetUniformOrder.Refine

/-! The same one-parameter sequence is admissible in every outer row of the target. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {Q : Atlas} {B : Window → Budget} {R : ℕ → Regulator}

def rows {α : Type} (R : ℕ → Regulator) (read : Regulator → α) (_ n : ℕ) := read (R n)

theorem stage_path (h : ∀ n, Stage Q G j c B n (R n)) (hc : IsCutoff c) :
    Path c (rows R Regulator.size) (rows R Regulator.mesh) (rows R Regulator.beta)
      (rows R Regulator.Z) where
  cutoff := hc
  positive _ n := (R n).positive
  blocks _ n := (R n).blocks
  spacing _ := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (h n).1.1.le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  coupling _ := tendsto_atTop_mono (fun n => (h n).1.2.1) tendsto_natCast_atTop_atTop
  period M := Eventually.of_forall fun _ =>
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop M).mono fun n hn =>
      hn.trans (h n).1.2.2

def repeated (R : ℕ → Regulator) (c : SU2 → ℝ) {k : ℕ}
    (l : Fin k → Paper.Field) : ArrayForm (Sites k) :=
  fun _ n => (R n).form c l

end
end TargetReconstruction.UniformOrder
