import ChargeLimit.VertexPanel

/-! First and second free-link derivatives as finite sums of local derivatives. -/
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

lemma along (p : Face N) (u v : U N) (t : ℝ) :
    grab p (line u v t) = line (grab p u) (grab p v) t := by
  rw [line,line,map_add,map_smul]

lemma first_sum (X : Chart.Field N) (u v : U N) :
    fderiv ℝ (Asymptotic.cost (shifted X)) u v =
      ∑ p ∈ faces N, fderiv ℝ (tile (readL p X)) (grab p u) (grab p v) := by
  have h1 := Chart.first (f:=Asymptotic.cost (shifted X)) (u:=v) (x:=u) (t:=0)
    ((smooth X).contDiffAt)
  rw [Chart.start] at h1
  apply h1.unique
  simp_rw [sum_cost,along]
  apply HasDerivAt.fun_sum
  intro p _
  have h2 := Chart.first (f:=tile (readL p X)) (u:=grab p v) (x:=grab p u) (t:=0)
    (tile_smooth _).contDiffAt
  rwa [Chart.start] at h2

def probe (i : I N) (p : Face N) := grab p (basis _ i)

def localH (u v b : Box) := hessian (tile b) 0 u v

theorem panel_sum (X : Chart.Field N) (i j : I N) :
    panel X i j = ∑ p ∈ faces N, localH (probe i p) (probe j p) (readL p X) := by
  rw [panel,Asymptotic.Gaussian.entries]
  have h1 := Chart.second (f:=Asymptotic.cost (shifted X)) (u:=basis _ i) (x:=0) (t:=0)
    (smooth X).contDiffAt (basis _ j)
  rw [Chart.start] at h1
  apply h1.unique
  simp_rw [first_sum,along,map_zero]
  apply HasDerivAt.fun_sum
  intro p _
  have h2 := Chart.second (f:=tile (readL p X)) (u:=probe i p) (x:=0) (t:=0)
    (tile_smooth _).contDiffAt (probe j p)
  rw [Chart.start] at h2
  exact h2

end ChargeLimit.FreeHessian
