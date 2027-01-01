import ChargeLimit.ProbeLocal
import ChargeLimit.VertexPanel

/-! Polynomial extension of an SU(2) displacement whose linear part lies in the Lie algebra. -/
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


def skew (M : Mat) : Mat := (1/2:ℝ) • (M - star M)
def restore (M : Mat) : Mat := 1 + skew M - (1/2:ℝ) • (star M * M)
def offset (g : SU2) : Mat := g.val - 1

@[simp] lemma restore_zero : restore 0 = 1 := by simp [restore,skew]
@[simp] lemma offset_one : offset (1:SU2) = 0 := by simp [offset]

lemma restore_smooth : ContDiff ℝ ∞ restore := by
  have h : ContDiff ℝ ∞ (star : Mat → Mat) := (starL' ℝ).contDiff
  exact (contDiff_const.add ((contDiff_id.sub h).const_smul (1/2:ℝ))).sub
    ((h.mul contDiff_id).const_smul (1/2:ℝ))

lemma restore_group (g : SU2) : restore (offset g) = g.val := by
  have h : star g.val * g.val = 1 := ((Matrix.mem_specialUnitaryGroup_iff.mp g.property).1).1
  simp only [restore, skew, offset,star_sub,star_one,sub_mul,mul_sub,h,one_mul,mul_one]
  module

lemma restore_tangent (g : SU2) : Tree.gen (Tree.coordinates (skew (offset g))) =
    skew (offset g) := by
  apply Tree.reconstruct
  · simp only [skew,star_smul,star_trivial,star_sub,star_star,← neg_smul]
    module
  rw [skew,Matrix.trace_smul,Matrix.trace_sub]
  have h : Matrix.trace (star (offset g)) = Matrix.trace (offset g) := by
    simp only [offset,star_sub,star_one,Matrix.trace_sub,Matrix.trace_fin_two,
      Matrix.star_apply,Chart.Coordinates.pair g |>.1]
    simp [add_comm]
  rw [h,sub_self,smul_zero]

lemma restore_deriv (M : Mat) :
    HasDerivAt (fun t : ℝ => restore (t • M)) (skew M) 0 := by
  have h : HasDerivAt (fun t : ℝ => t • M) M 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const M
  have hu := ((hasDerivAt_const (0:ℝ) (1:Mat)).add
    ((h.sub h.star).const_smul (1/2:ℝ))).sub ((h.star.mul h).const_smul (1/2:ℝ))
  simpa [restore,skew,Pi.add_def,Pi.sub_def,Pi.mul_def] using hu

end ChargeLimit.Laplace.Probe
