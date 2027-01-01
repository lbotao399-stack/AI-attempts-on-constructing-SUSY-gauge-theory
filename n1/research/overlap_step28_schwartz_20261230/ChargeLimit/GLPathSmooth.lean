import ChargeLimit.GLPath
import ChargeLimit.GLComponents

/-! Smooth Fourier multipliers for the four tangent legs and the ordered background transport. -/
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

lemma star_s (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (fun y => star (f y)) x :=
  Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp x hf

lemma leg_s (hr : ContDiffAt ℝ ∞ R x) (hu : ContDiffAt ℝ ∞ U x) (a m n p : Fin 4) :
    ContDiffAt ℝ ∞ (fun y => leg (R y) (U y) a m n p) x := by
  fin_cases p
  · exact contDiffAt_const
  · exact (z_component hr hu m).mul contDiffAt_const
  · exact ((z_component hr hu n).mul contDiffAt_const).neg
  exact contDiffAt_const

lemma transport_s (hr : ContDiffAt ℝ ∞ R x) (hu : ContDiffAt ℝ ∞ U x) (i m n p : Fin 4) :
    ContDiffAt ℝ ∞ (fun y => transport i (R y) (U y) m n p) x := by
  have hx : ContDiffAt ℝ ∞ (fun y => inc m i + z (R y) (U y) m * inc n i -
      z (R y) (U y) n * inc m i) x :=
    (contDiffAt_const.add ((z_component hr hu m).mul contDiffAt_const)).sub
      ((z_component hr hu n).mul contDiffAt_const)
  fin_cases p
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact hx
  exact hx.sub contDiffAt_const

lemma faces_s {F : E → Tile}
    (hf : ∀ m n, ContDiffAt ℝ ∞ (fun y => F y m n) x) :
    ContDiffAt ℝ ∞ (fun y => faces (F y)) x := by
  unfold faces
  exact (ContDiffAt.sum fun m _ => ContDiffAt.sum fun n _ => hf m n).div_const 2

end ChargeLimit.VectorLoop
