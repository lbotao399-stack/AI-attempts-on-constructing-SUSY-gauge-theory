import ChargeLimit.VertexSmooth

/-! Derivatives of the finite free Hessian as exact sums of local vertices. -/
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

open LogDet (speed)
variable {M : ℝ}

def firstTerm (X : Chart.Field N) (p : Face N) (i j : I N) (t : ℝ) :=
  fderiv ℝ (localH (probe i p) (probe j p)) (line 0 (readL p X) t) (readL p X)

def secondTerm (X : Chart.Field N) (p : Face N) (i j : I N) :=
  diag (localH (probe i p) (probe j p)) 0 (readL p X)

lemma good (u v : Box) : ContDiff ℝ 2 (localH u v) :=
  (localH_smooth u v).of_le (WithTop.coe_le_coe.mpr (le_top (a:=(2:ENat))))

lemma first_ray (X : Chart.Field N) (i j : I N) (t : ℝ) :
    speed (ray X) t i j = ∑ p ∈ faces N, firstTerm X p i j t := by
  have he : (fun s => ray X s i j) = fun s =>
      ∑ p ∈ faces N, localH (probe i p) (probe j p) (line 0 (readL p X) s) := by
    funext s
    simp only [ray,panel_sum,line,zero_add,map_smul]
  change _root_.deriv (fun s => ray X s i j) t = _
  rw [he]
  exact (HasDerivAt.fun_sum (A:=fun p s =>
    localH (probe i p) (probe j p) (line 0 (readL p X) s))
    (fun p _ => Chart.first (good _ _).contDiffAt)).deriv

lemma second_ray (X : Chart.Field N) (i j : I N) :
    speed (speed (ray X)) 0 i j = ∑ p ∈ faces N, secondTerm X p i j := by
  have he (p : Face N) : HasDerivAt (firstTerm X p i j) (secondTerm X p i j) 0 := by
    have h := Chart.second (x:=0) (u:=readL p X) (t:=0)
      (good (probe i p) (probe j p)).contDiffAt (readL p X)
    rw [Chart.start] at h
    exact h
  change _root_.deriv (fun s => speed (ray X) s i j) 0 = _
  simp_rw [first_ray]
  exact (HasDerivAt.fun_sum (A:=fun p => firstTerm X p i j) (fun p _ => he p)).deriv

end ChargeLimit.FreeHessian
