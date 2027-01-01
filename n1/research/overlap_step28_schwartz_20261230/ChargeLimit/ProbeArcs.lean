import ChargeLimit.ProbeTile

/-! Matching the velocity of every polynomial displacement with an admissible free-link curve. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace.Probe

open scoped ContDiff

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord Face faces)
open Chart (Box field slot link)
open Tree (Mat Vec)
open FreeHessian (shifted readL)
variable {N : ℕ+} {β r R s C K D κ : ℝ} {c : SU2 → ℝ} {X W : Chart.Field N}
  {V : GaugeField N} {Y : Links (Free N)} {p : Face N}


open Thermal.Model (Fields)

def aim (g : SU2) (t : ℝ) := Tree.chart (Tree.coordinates (skew (offset g))) t
def motion (Y : Links (Free N)) (t : ℝ) : Links (Free N) := fun e => aim (Y e) t

@[simp] lemma initial (g : SU2) : aim g 0 = 1 := (Tree.realize _).initial
@[simp] lemma motion_zero (Y : Links (Free N)) : motion Y 0 = 1 := funext fun _ => initial _

lemma motion_eq (e : Edge (N*2)) (Y : Links (Free N)) (t : ℝ) :
    fill (1:GaugeField N) (motion Y t) e = aim (fill 1 Y e) t := by
  have h : aim 1 t = 1 := by
    simp [aim,skew,Tree.coordinates,Tree.chart,Tree.axis,Adapter.old,arc_zero]
  rcases TreeHaar.cases_edge e with ⟨a,rfl⟩|⟨a,rfl⟩|⟨a,rfl⟩
  · simp [TreeHaar.branch_fill,h]
  · simp [TreeHaar.last,h]
  simp [TreeHaar.free,motion]

def linear (X : Chart.Field N) (Y : Links (Free N)) (t : ℝ) : Fields N :=
  fun e => (field X e).val * restore (t • offset (fill (1:GaugeField N) Y e))

def physical (X : Chart.Field N) (Y : Links (Free N)) (t : ℝ) :=
  Laplace.point (field X * fill (1:GaugeField N) (motion Y t))

def speed (X : Chart.Field N) (Y : Links (Free N)) : Fields N :=
  fun e => (field X e).val * skew (offset (fill (1:GaugeField N) Y e))

lemma same (X : Chart.Field N) (Y : Links (Free N)) : linear X Y 0 = physical X Y 0 := by
  funext e
  simp [linear,physical,Laplace.point,Laplace.unit]

lemma linear_deriv (X : Chart.Field N) (Y : Links (Free N)) :
    HasDerivAt (linear X Y) (speed X Y) 0 :=
  hasDerivAt_pi.mpr fun e => (restore_deriv _).const_mul (field X e).val

lemma physical_deriv (X : Chart.Field N) (Y : Links (Free N)) :
    HasDerivAt (physical X Y) (speed X Y) 0 := by
  apply hasDerivAt_pi.mpr
  intro e
  let g := fill (1:GaugeField N) Y e
  have hd : HasDerivAt (fun t => (aim g t).val) (skew (offset g)) 0 := by
    have hm := (Tree.realize (Tree.coordinates (skew (offset g)))).matrix
    rw [restore_tangent] at hm
    exact hm
  have hu : (fun t => physical X Y t e) = fun t => (field X e).val * (aim g t).val := by
    funext t
    unfold physical Laplace.point
    rw [Pi.mul_apply,motion_eq]
    rfl
  rw [hu]
  exact hd.const_mul _

end ChargeLimit.Laplace.Probe
