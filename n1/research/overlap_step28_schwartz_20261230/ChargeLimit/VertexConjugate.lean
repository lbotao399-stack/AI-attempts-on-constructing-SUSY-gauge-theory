import ChargeLimit.VertexFlip

/-! Conjugation covariance of the free Hessian from the diagonal and mixed variations. -/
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

lemma axis_sign (a : Fin 3) (i : I N) :
    swap a (basis (Free N) i) = parity a i.2 • basis (Free N) i := by
  funext e b
  rw [← at_idx (swap a (basis _ i)) (e,b),← at_idx (parity a i.2 • basis _ i) (e,b),
    commute,map_smul,extend_axis,flip,Pi.smul_apply,smul_eq_mul]
  by_cases he : i = (e,b)
  · subst i; rfl
  simp [Chart.unit,he]

lemma diag_sign (a : Fin 3) (X : Chart.Field N) (u : U N) :
    diag (Asymptotic.cost (shifted (flip a X))) 0 (swap a u) =
    diag (Asymptotic.cost (shifted X)) 0 u := by
  rw [← Chart.along (smooth _).contDiffAt,← Chart.along (smooth _).contDiffAt]
  simp only [line,zero_add,← map_smul,invariant]

lemma mixed_sign (a : Fin 3) (X : Chart.Field N) (u v : U N) :
    hessian (Asymptotic.cost (shifted (flip a X))) 0 (swap a u) (swap a v) =
    hessian (Asymptotic.cost (shifted X)) 0 u v := by
  have hs (Y : Chart.Field N) (w z : U N) :
      hessian (Asymptotic.cost (shifted Y)) 0 w z =
      hessian (Asymptotic.cost (shifted Y)) 0 z w :=
    (smooth Y).contDiffAt.isSymmSndFDerivAt (by norm_num) _ _
  have hh := diag_sign a X (u+v)
  have hu := diag_sign a X u
  have hv := diag_sign a X v
  simp only [diag,map_add,add_apply,hs (flip a X) (swap a v) (swap a u),hs X v u] at hh
  unfold diag at hu hv
  linarith only [hh,hu,hv]

end ChargeLimit.FreeHessian
