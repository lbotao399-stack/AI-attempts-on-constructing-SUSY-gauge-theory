import ChargeLimit.ShellVacuum

/-! Polarize the action identity to fix the factor four in the free Hessian. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FreeHessian

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

open Chart (Field Index Near mask unit hessian action diag line block massRow farRow far)
open Asymptotic.Gaussian (Axis basis matrix determinant)
open Fluctuation (energy center)
open LocalHaar (put)

variable {i j : I N} (L : Bounds c)

include L in
lemma quadratic (u : U N) :
    diag (action c 0) 0 (extend N u) = 4 * diag (cost N) 0 u := by
  have ha := (L.ready L.zero_le (L.origin (N:=N))).smooth
  have he : (fun t => action c 0 (line 0 (extend N u) t)) =
      fun t => 4 * cost N (line 0 u t) := by
    funext t
    simp only [line,zero_add,← map_smul,action_eq]
  rw [← Chart.along ha,← Chart.along (cost_smooth N).contDiffAt,he,
    iteratedDeriv_const_mul_field]

include L in
lemma joint (u v : U N) :
    hessian (action c 0) 0 (extend N u) (extend N v) = 4 * hessian (cost N) 0 u v := by
  have ha := (L.ready L.zero_le (L.origin (N:=N))).smooth
  have hs : hessian (action c 0) 0 (extend N v) (extend N u) =
      hessian (action c 0) 0 (extend N u) (extend N v) :=
    ha.isSymmSndFDerivAt (by norm_num) _ _
  have hh : hessian (cost N) 0 v u = hessian (cost N) 0 u v :=
    (cost_smooth N).contDiffAt.isSymmSndFDerivAt (by norm_num) _ _
  have he := quadratic L (u+v)
  simp only [diag,map_add,add_apply,hs,hh] at he
  have hu := quadratic L u
  have hv := quadratic L v
  unfold diag at hu hv
  linarith only [hu,hv,he]

end ChargeLimit.FreeHessian
