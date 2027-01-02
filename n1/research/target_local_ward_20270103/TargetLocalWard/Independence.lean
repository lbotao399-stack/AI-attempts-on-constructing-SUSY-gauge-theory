import TargetLocalWard.Isotropy
import TargetLocalWard.HessPull

/-! A common colour form and a chart-independent Hessian, including the two concrete SU(2) charts. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper
variable {N : ℕ+} {ρ σ : Chart N}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {P : Set (Edge N)} {f : GaugeField N → Y}
theorem common_axis (hd : ContDiffAt ℝ 2 (readField ρ f) 0)
    (he : ContDiffAt ℝ 2 (readField σ f) 0) (a : Fin 3) (u v : Line N) :
    hess (readField ρ f) (axis a u) (axis a v) =
      hess (readField σ f) (axis a u) (axis a v) := by
  have eq : readField ρ f ∘ axis a = readField σ f ∘ axis a := by
    funext w
    exact congrArg f (agree_on_axis ρ σ a w)
  rw [← hess_pull (axis a) hd, ← hess_pull (axis a) he, eq]

theorem independent (h : PatchLaw ρ P f) (h' : PatchLaw σ P f)
    (hd : ContDiffAt ℝ 2 (readField ρ f) 0) (he : ContDiffAt ℝ 2 (readField σ f) 0) :
    hess (readField ρ f) = hess (readField σ f) := by
  ext x y
  rw [sum_colour h hd, sum_colour h' he]
  exact Finset.sum_congr rfl fun a _ => common_axis hd he 0 (x a) (y a)

end
end TargetLocalWard

#print axioms TargetLocalWard.common_axis
#print axioms TargetLocalWard.independent
