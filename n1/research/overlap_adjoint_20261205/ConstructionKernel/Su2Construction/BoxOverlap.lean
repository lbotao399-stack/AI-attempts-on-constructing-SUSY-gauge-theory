import Su2Construction.BoxWilson
import Su2Construction.BoxReflect

/-! The very same finite hopping polynomial as in the operator error
estimate is an exact common insertion across large boxes. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied

variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}

open Torus
variable {n k : ℕ} [NeZero n]

variable {d b l : ℕ} [NeZero l] {x y : CoverSite}

variable {a c : BoxScalar} {u v : BoxVector} {X Y : BoxTest}


theorem boxRange.polynomial (k : ℕ) :
    boxRange (1+2*k) (fun _ U => partialOverlap k U) := by
  let W : BoxMatrix := fun _ U => wilsonH U
  let D : BoxMatrix := 1 - (1/256:ℂ) • W^2
  have hw : boxRange 1 W := boxRange.wilson
  have hd : boxRange 2 D := boxRange.one.sub ((hw.pow 2).smul (1/256))
  have hs := boxRange.sum (b:=2*k) (Finset.range k)
    (fun j => (signCoeff j : ℂ) • D^j) (fun j hj =>
      ((hd.pow j).mono (Nat.mul_le_mul_left 2 (Finset.mem_range.mp hj).le)).smul _)
  have hp := (spin gradingSpin).mul ((hw.smul (1/16)).mul hs)
  rw [Nat.zero_add] at hp
  convert (boxRange.one.add hp).smul (1/2) using 1
  funext r U
  simp only [Pi.smul_apply,Pi.mul_apply,Pi.one_apply,Pi.add_apply,Finset.sum_apply,Pi.pow_apply,
    Pi.sub_apply,D,W,partialOverlap,chir,slack]

theorem box_dressed (v : Fin k → BoxVector) (hc : cylinder d c) (hv : ∀ i, boxVector d (v i))
    {A : BoxMatrix} (ha : boxRange b A) :
    boxTest (d+b) (fun r => dressed r (c r) (fun U j => v j r U) (A r)) :=
  boxTest.word _ _ (hc.mono (Nat.le_add_right _ _)) (fun i => ha (hv i))

theorem box_polynomial (v : Fin k → BoxVector) (hc : cylinder d c)
    (hv : ∀ i, boxVector d (v i)) (p : ℕ) :
    boxTest (d+(1+2*p))
      (fun r => dressed r (c r) (fun U j => v j r U) (partialOverlap p)) :=
  box_dressed v hc hv (boxRange.polynomial p)

theorem box_chart_bridge (h : boxTest d X) (z : ℂ)
    (r s : FixedRegulator) (hr : 2*d < r.geometry.n) (hs : 2*d < s.geometry.n)
    (U : r.gaugeConfig) (V : s.gaugeConfig) (ha : agreesIn d U V) :
    ExteriorAlgebra.map (bridgeRow d r.geometry.n s.geometry.n)
        (wick r.geometry.n z (X r U)) =
      wick s.geometry.n z
        (ExteriorAlgebra.map (bridgeRow d r.geometry.n s.geometry.n) (X r U)) := by
  rw [h.bridge r s hr hs U V ha]
  exact (h.change z).bridge r s hr hs U V ha

theorem box_pair_bridge (h : boxTest d X) (g : boxTest d Y)
    (r s : FixedRegulator) (hr : 2*(d+1) < r.geometry.n) (hs : 2*(d+1) < s.geometry.n)
    (U : r.gaugeConfig) (V : s.gaugeConfig) (ha : agreesIn (d+1) U V) :
    ExteriorAlgebra.map (bridgeRow (d+1) r.geometry.n s.geometry.n)
        (composeChart r (reflected r (X r)) (Y r) U) =
      composeChart s (reflected s (X s)) (Y s) V :=
  (h.reflected_product g).bridge r s hr hs U V ha

end XuGap.Su2Construction
end
