import ChargeLimit.BrickDeviation
import ChargeLimit.BrickVolume
import ChargeLimit.BrickSum
import ChargeLimit.BrickSlow

/-! Volume-independent exponential bounds after subtracting the bare Wilson Hessian from the averaged second derivative. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.BoxLaw

open Chart (Index Bounds hessian action here read slot line)
open FreeHessian (I idx)
open LocalResponse (steps Damped Core Coarse cross lift)
open Force (Face faces visits)
open Brascamp.Mesh (Lower Potential Regular Smooth mean covariance cost Centered)
variable {N : ℕ+} {c : SU2 → ℝ} {β r a b t s κ p q K M : ℝ}
variable {i j : I N} {x y z : Index N} {X Y Z : Chart.Field N} {f : Face N}
variable {u v w : Flat N} {W : Chart.Field N} {δ : ℝ}
variable {L : Bounds c} {F G : Flat N → ℝ} {C : ℝ}
open Chart (Box)
open FreeHessian (readL)
open Laplace.Probe (diff)

def stiffness (β : ℝ) (Y Z : Chart.Field N) (u : Flat N) :=
  hessian (energy β) (embed N u) Y Z

lemma Region.stiff (R : Region L r β) (Y Z : Chart.Field N) :
    Regular r (stiffness β Y Z) := by
  intro u hu
  have hh := Chart.continuous_hessian (smooth L (R.bound hu) β)
  exact ((hh.comp (embed N).continuous.continuousAt).clm_apply continuousAt_const).clm_apply
    continuousAt_const

lemma Region.separate (R : Region L r β) (Y Z : Chart.Field N) :
    avg r β (stiffness β Y Z) - β * hessian wilson 0 Y Z =
      avg r β (fun u => β * deviation Y Z u) +
      avg r β (fun u => hessian barrier (embed N u) Y Z) := by
  have hd : Regular r (fun u => β * deviation Y Z u) :=
    fun u hu => continuousAt_const.mul (regular_deviation r Y Z u hu)
  rw [← R.add hd (R.barrier_regular Y Z),← R.const N (β * hessian wilson 0 Y Z),
    ← R.sub (R.stiff Y Z) (fun _ _ => continuousAt_const)]
  refine avg_congr R.pos _ fun u hu => ?_
  rw [stiffness,energy_hess (small L (R.bound hu)),deviation]
  ring

def driftCap (p q K M : ℝ) :=
  12288*M * (K/q)^2 * (4 * LocalResponse.total p 0) + 4*K^2 * LocalResponse.total p 0

theorem Region.stiff_bound (R : Region L r β) (h : Rate L p q) (g : Core q K)
    (m : TileBound M) (hx : Damped q K x Y) (hy : Damped q K y Z) :
    |avg r β (stiffness β Y Z) - β * hessian wilson 0 Y Z| ≤
      driftCap p q K M * p ^ steps x y := by
  have hm := m.pos
  have hv := Brascamp.Mesh.mean_bounded R.pos (R.law N) (R.barrier_regular Y Z)
    (fun u hu => h.volume g (small L (R.bound hu)) hx hy)
  rw [R.separate]
  exact (abs_add_le _ _).trans ((add_le_add ((R.wilson_mean m Y Z).trans
    (mul_le_mul_of_nonneg_left (h.faces g hx hy) (by positivity))) hv).trans_eq (by
      unfold driftCap
      ring))

end ChargeLimit.BoxLaw
