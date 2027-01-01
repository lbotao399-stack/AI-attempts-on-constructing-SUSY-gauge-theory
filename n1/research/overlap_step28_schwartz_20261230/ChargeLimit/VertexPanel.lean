import ChargeLimit.VertexField

/-! A fixed smooth two-box plaquette and the free data seen by its corners. -/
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

lemma local_smooth : ContDiff ℝ ∞ localEnergy := by
  have h (i : Fin 4) : ContDiff ℝ ∞ (fun v : Box × Box =>
      (link (v.1 i)).val * (link (v.2 i)).val) := by
    have hh : ContDiff ℝ ∞ (fun v : Box => (link (v i)).val) :=
      (Bounds.links_all ∞).comp (contDiff_apply ℝ _ i)
    exact (hh.comp contDiff_fst).mul (hh.comp contDiff_snd)
  exact contDiff_const.sub ((Tree.realTrace.contDiff.comp (((h 0).mul (h 1)).mul
    ((starL' ℝ).contDiff.comp ((h 2).mul (h 3))))).div_const 2)

def readL (p : Face N) : Chart.Field N →ₗ[ℝ] Box where
  toFun := Chart.read p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def grab (p : Face N) : U N →ₗ[ℝ] Box := (readL p).comp (extend N)

def tile (b : Box) (z : Box) := localEnergy (b,z)

lemma tile_smooth (b : Box) : ContDiff ℝ 2 (tile b) :=
  (local_smooth.of_le (WithTop.coe_le_coe.mpr (le_top (a:=(2:ENat))))).comp
    (contDiff_const.prodMk contDiff_id)

lemma sum_cost (X : Chart.Field N) (u : U N) :
    Asymptotic.cost (shifted X) u =
      ∑ p ∈ faces N, tile (readL p X) (grab p u) := decompose X u

lemma smooth (X : Chart.Field N) : ContDiff ℝ 2 (Asymptotic.cost (shifted X)) := by
  have he := funext (sum_cost X)
  rw [he]
  exact ContDiff.sum fun p _ =>
    (tile_smooth _).comp (grab p).toContinuousLinearMap.contDiff

end ChargeLimit.FreeHessian
