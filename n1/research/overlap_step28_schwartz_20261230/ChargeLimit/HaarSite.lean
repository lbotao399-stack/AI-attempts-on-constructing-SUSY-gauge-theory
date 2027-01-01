import ChargeLimit.HaarLaw
import ChargeLimit.TraceSmooth

/-! The translated logarithm on one link and its smooth coordinate Jacobian. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalHaar

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Tree (Vec Mat)
open Chart (link)
open Chart.Coordinates (log ambient)
variable {x y : Links E} {u v : Space E} {a b d : ℝ}

open scoped ContDiff

def chartMap (x : Mat) (v : Vec) := ambient (x * (link v).val)
def offset (g : SU2) : Vec → Vec := chartMap (g⁻¹).val
def linear (x : Mat) (v : Vec) := fderiv ℝ (chartMap x) v
def value (g : SU2) (v : Vec) := |(linear (g⁻¹).val v).det|

lemma offset_eq (g : SU2) (v : Vec) : offset g v = log (g⁻¹ * link v) := rfl

lemma smooth_one : ContDiffAt ℝ ∞ (Function.uncurry chartMap) (1,0) := by
  have h : ContDiff ℝ ∞ (fun p : Mat × Vec => p.1 * (link p.2).val) :=
    contDiff_fst.mul ((Chart.Bounds.links_all ∞).comp contDiff_snd)
  have hm : ContDiffAt ℝ ∞ ambient ((1:Mat) * (link 0).val) := by
    rw [Chart.link_zero,one_mul]
    exact Chart.Coordinates.ambient_smooth.of_le (by simp)
  exact hm.comp (1,0) h.contDiffAt

lemma linear_smooth : ContDiffAt ℝ ∞ (Function.uncurry linear) (1,0) := by
  let f := fun p : Mat × Vec => chartMap p.1
  have hf : ContDiffAt ℝ ∞ (Function.uncurry f) ((1,0),0) :=
    smooth_one.comp (f:=fun z : (Mat × Vec) × Vec => (z.1.1,z.2)) ((1,0),0)
      ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  exact hf.fderiv (g:=Prod.snd) (m:=∞) contDiffAt_snd (by simp)

lemma linear_zero : linear 1 0 = ContinuousLinearMap.id ℝ Vec := by
  have he : chartMap 1 =ᶠ[𝓝 0] id := by
    filter_upwards [Chart.Coordinates.read_link] with u hu
    rw [chartMap,one_mul]
    exact hu
  rw [linear,he.fderiv_eq,fderiv_id]

end ChargeLimit.LocalHaar
