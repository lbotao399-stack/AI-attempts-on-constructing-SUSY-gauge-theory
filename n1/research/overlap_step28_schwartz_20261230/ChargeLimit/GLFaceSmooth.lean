import ChargeLimit.GLPathSmooth
import ChargeLimit.GLFace

/-! Smoothness at zero radial scale for the translated connection and the two ordered curvature insertions. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
variable {A B D : Type}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
  {R H : E → ℝ} {U V W : E → Space}
variable {p q : Fin 4} {f g : E → ℂ}

lemma curl_s (hr : ContDiffAt ℝ ∞ R x) (hu : ContDiffAt ℝ ∞ U x) (a m n : Fin 4) :
    ContDiffAt ℝ ∞ (fun y => curl (R y) (U y) a m n) x :=
  ((diff_smooth hr hu m).mul contDiffAt_const).sub ((diff_smooth hr hu n).mul contDiffAt_const)

lemma rotated_s (hr : ContDiffAt ℝ ∞ R x) (hu : ContDiffAt ℝ ∞ U x)
    (hw : ContDiffAt ℝ ∞ W x) (l : ℝ) (i a m n : Fin 4) :
    ContDiffAt ℝ ∞ (fun y => rotated l i (R y) (U y) (W y) a m n) x := by
  unfold rotated
  exact contDiffAt_const.mul (ContDiffAt.sum fun p _ =>
    (leg_s hr hu a m n p).mul (transport_s hr hw i m n p))

lemma alternator_s (hr : ContDiffAt ℝ ∞ R x) (hv : ContDiffAt ℝ ∞ V x)
    (hu : ContDiffAt ℝ ∞ U x) (a b m n : Fin 4) :
    ContDiffAt ℝ ∞ (fun y => alternator (R y) (V y) (U y) a b m n) x := by
  unfold alternator
  exact ContDiffAt.sum fun p _ => ContDiffAt.sum fun q _ =>
    ((star_s (leg_s hr hv a m n p)).mul (leg_s hr hu b m n q)).mul contDiffAt_const

lemma vertex_s (hr : ContDiffAt ℝ ∞ R x) (hu : ContDiffAt ℝ ∞ U x)
    (hw : ContDiffAt ℝ ∞ W x) (l : ℝ) (i a b m n : Fin 4) :
    ContDiffAt ℝ ∞ (fun y => vertex l i (R y) (U y) (W y) a b m n) x := by
  have hv := hu.add hw
  have A := (star_s (curl_s hr hv a m n)).mul (rotated_s hr hu hw l i b m n)
  have B := (star_s (rotated_s hr hv hw.neg l i a m n)).mul (curl_s hr hu b m n)
  exact (A.add B).sub ((contDiffAt_const.mul (curl_s hr hw i m n)).mul
    (alternator_s hr hv hu a b m n))

end ChargeLimit.VectorLoop
