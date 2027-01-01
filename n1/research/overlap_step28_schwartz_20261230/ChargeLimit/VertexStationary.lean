import ChargeLimit.VertexInvariant

/-! The unminimized determinant has zero first variation at the trivial fine field. -/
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

open Chart (Box sq link field slot)
open Force (Face faces visits)
open scoped ContDiff
variable {X Y Z : Chart.Field N} {p : Face N} {u v : U N} {t : ℝ}

lemma cancellation (X : Chart.Field N) : X + flip 0 X + flip 1 X + flip 2 X = 0 := by
  funext ⟨e,i⟩
  fin_cases i <;> simp +decide [flip,parity]

lemma direction (hc : IsCutoff c) (a : Fin 3) (X : Chart.Field N) :
    fderiv ℝ potential 0 (flip a X) = fderiv ℝ potential 0 X := by
  have hd (Y : Chart.Field N) : HasDerivAt (fun t : ℝ => potential (line 0 Y t))
      (fderiv ℝ potential 0 Y) 0 := by
    have hh := Chart.first (x:=0) (u:=Y) (f:=potential) (t:=0)
      (by rw [Chart.start]; exact potential_smooth hc N)
    rwa [Chart.start] at hh
  apply (hd _).unique
  apply (hd X).congr_of_eventuallyEq
  exact Eventually.of_forall fun t => by
    change potential (line 0 (flip a X) t) = potential (line 0 X t)
    rw [line,line,zero_add,zero_add,← potential_flip a (t • X)]
    congr 1
    funext i
    simp only [flip,Pi.smul_apply,smul_eq_mul]
    ring

theorem stationary (hc : IsCutoff c) (N : ℕ+) :
    fderiv ℝ (potential (N:=N)) 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro X
  have hh := congrArg (fderiv ℝ (potential (N:=N)) 0) (cancellation X)
  simp only [map_add,direction hc,map_zero] at hh
  rw [zero_apply]
  linarith

end ChargeLimit.FreeHessian
