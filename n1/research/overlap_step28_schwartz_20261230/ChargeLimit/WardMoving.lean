import ChargeLimit.WardPath
import ChargeLimit.WardSecant

/-! The derivative can be read along any sequence of positive
mesh widths. No rate of convergence is imposed on the table. -/
noncomputable section
open Paper Filter Set Metric
open scoped SchwartzMap Topology
namespace ChargeLimit.LatticeWard
open Ordered
variable {N : ℕ+} {a : ℝ} {k : ℕ} {f : 𝓢(Points k,ℂ)} {L : Regulators}
open LineDeriv

def step (L : Regulators) (l : Fin k → Paper.Field) (f : 𝓢(Points k,ℂ)) (v : Points k)
    (n : ℕ) (r : ℝ) :=
  (path L l f v n r - L.correlation l f n) / (r:ℂ)

theorem moving_error (hl : BoundedAt L k) (l : Fin k → Paper.Field)
    (hf : TimeOrdered f) (v : Points k) {r : ℕ → ℝ}
    (hp : ∀ n, 0 < r n) (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => step L l f v n (r n) - L.correlation l (diff v f) n) atTop (𝓝 0) := by
  have hu (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ t in 𝓝 0, ∀ n,
      ‖path L l (diff v f) v n t - path L l (diff v f) v n 0‖ < ε := by
    simp only [path_zero]
    exact small_shift hl (diff_supported hf v) l (-v) he
  simpa only [step,path_zero] using secant_limit hp hr _ _ (path_derivative L l f v) hu

theorem moving {D : Data} (hl : ConvergesAt L D k) (l : Fin k → Paper.Field)
    (hf : TimeOrdered f) (v : Points k) {r : ℕ → ℝ}
    (hp : ∀ n, 0 < r n) (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => step L l f v n (r n)) atTop (𝓝 (D.get l (diff v f))) := by
  simpa only [sub_add_cancel,zero_add] using
    (moving_error hl.bounded l hf v hp hr).add (hl l _ (diff_supported hf v))

end ChargeLimit.LatticeWard
