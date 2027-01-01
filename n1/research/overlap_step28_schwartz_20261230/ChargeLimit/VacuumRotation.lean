import ChargeLimit.VacuumOverlap

/-! Gauge invariance and the four conjugations force the first massless log derivative to vanish. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Vacuum
open Laplace (point Ambient)
open Tree (Tangent)
open Model (Smooth)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {V : GaugeField N}

open Model (inward vector quarter)

def velocity (A : Tree.Links N) (r : SU2) : Bundle N :=
  fun e => inward r (Tree.gen (vector A e))

def rotate (r : SU2) (X : Bundle N) : Bundle N := fun e => inward r (X e)

lemma turn (r : SU2) (V : GaugeField N) :
    rotate r (point V) = point (gaugeTransform (fun _ => r⁻¹) V) := by
  funext e
  simp only [point,rotate,inward,gaugeTransform,inv_inv]
  rfl

lemma unit (r : SU2) (N : ℕ+) : rotate r (point (1:GaugeField N)) = point (1:GaugeField N) := by
  rw [turn,show gaugeTransform (fun _ => r⁻¹) (1:GaugeField N) = 1 from by
    funext e; simp [gaugeTransform]]

lemma invariant (cut : Lattice N) (r : SU2) (hr : Regular V) :
    potential cut (rotate r (point V)) = Real.log (gluinoIntegral cut V 0 0).re := by
  let f : Lattice N → SU2 := fun _ => r⁻¹
  rw [potential,turn,factor_value cut (regular_gauge V f hr),gluino_gauge cut V f hr,
    Matrix.mul_zero,Matrix.zero_mul]

lemma deriv_turn (k : Tangent P A) (r : SU2) :
    HasDerivAt (fun t => rotate r (point (P t))) (velocity A r) 0 := by
  refine hasDerivAt_pi.mpr fun e => ?_
  exact ((k e.1 e.2).matrix.const_mul (r⁻¹).val).mul_const r.val

lemma sum_zero (A : Tree.Links N) :
    velocity A 1 + velocity A (quarter 0) + velocity A (quarter 1) + velocity A (quarter 2) = 0 := by
  funext e
  exact Model.twirl ((Tree.realize (vector A e)).traceless)

def logPf (cut : Lattice N) (V : GaugeField N) := Real.log (gluinoIntegral cut V 0 0).re

lemma first (hc : IsCutoff c) (k : Tangent P A) (cut : Lattice N) (r : SU2) :
    HasDerivAt (fun t => logPf cut (P t))
      (fderiv ℝ (potential cut) (point (1:GaugeField N)) (velocity A r)) 0 := by
  have he : rotate r (point (P 0)) = point (1:GaugeField N) := by rw [k.cold,unit]
  have hf : HasFDerivAt (potential cut) (fderiv ℝ (potential cut) (point (1:GaugeField N)))
      (rotate r (point (P 0))) := by
    rw [he]
    exact ((regularity cut 2).differentiableAt (by norm_num)).hasFDerivAt
  apply (hf.comp_hasDerivAt 0 (deriv_turn k r)).congr_of_eventuallyEq
  exact (Signed.regular hc k).mono fun _ hr => (invariant cut r hr).symm

theorem stationary (hc : IsCutoff c) (k : Tangent P A) (cut : Lattice N) :
    HasDerivAt (fun t => logPf cut (P t)) 0 0 := by
  have h (r : SU2) := (first hc k cut r).deriv
  have he := congrArg (fderiv ℝ (potential cut) (point (1:GaugeField N))) (sum_zero A)
  simp only [map_add,map_zero,← h] at he
  apply (first hc k cut 1).congr_deriv
  rw [← h]
  linarith

end Vacuum

end ChargeLimit.Thermal
