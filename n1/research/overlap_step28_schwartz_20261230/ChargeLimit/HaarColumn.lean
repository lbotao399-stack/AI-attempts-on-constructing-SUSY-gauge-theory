import ChargeLimit.HaarAxes
import ChargeLimit.HaarGerm

/-! The column in an ordered chart is the generator conjugated by the axes to its right. -/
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

variable {g : SU2} {w z : Vec}

open Thermal.Model (inward)
open Adapter (old)
open Matrix

def basis (i : Fin 3) : Vec := Pi.single i 1

lemma column (u : Vec) (i : Fin 3) (g : SU2) (v : Vec)
    (hr : ∀ t, (link u)⁻¹ * link (Chart.line u (basis i) t) = g⁻¹ * old i t * g)
    (hc : Tree.gen v = (-Complex.I/2) • inward g (pauli i)) :
    linear ((link u)⁻¹).val u (basis i) = v := by
  have ha := (chart_diff u).hasFDerivAt
  have hd : HasFDerivAt (offset (link u)) (linear ((link u)⁻¹).val u) (Chart.line u (basis i) 0) := by
    rw [Chart.start]
    exact ha
  have h := hd.comp_hasDerivAt 0 (Chart.deriv_line u (basis i) 0)
  have he : HasDerivAt (fun t => (g⁻¹ * old i t * g).val) (Tree.gen v) 0 := by
    have hl : HasDerivAt (fun t => (old i t).val) ((-Complex.I/2) • pauli i) 0 := by
      simpa only [Tree.axis,one_mul,Complex.ofReal_one,mul_one] using (Tree.single i 1).matrix
    rw [hc,inward,← Matrix.smul_mul,← Matrix.mul_smul]
    exact (hl.const_mul (g⁻¹).val).mul_const g.val
  have hb : HasFDerivAt ambient (fderiv ℝ ambient 1) (g⁻¹ * old i 0 * g).val := by
    rw [old,mul_zero,arc_zero,mul_one,inv_mul_cancel]
    exact (Chart.Coordinates.ambient_smooth.differentiableAt (by simp)).hasFDerivAt
  have hv := hb.comp_hasDerivAt 0 he
  rw [tangent_read] at hv
  apply h.unique
  exact hv.congr_of_eventuallyEq (Eventually.of_forall fun t => by
    simp only [Function.comp_apply,offset_eq,hr]; rfl)

end ChargeLimit.LocalHaar
