import Su2Construction.BoxData
import Su2Construction.DressMap
import Su2Construction.DegreeData
import Su2Construction.SmearData

/-! Exact common embeddings on a signed cube. Only insertion polynomials
are transported. The two background measures may be different. -/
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

open Torus

structure BoxLaw : Prop where
  vector {d : ℕ} {v : BoxVector} (hv : boxVector d v)
      (r s : FixedRegulator) (hr : 2*d < r.geometry.n) (hs : 2*d < s.geometry.n)
      (U : r.gaugeConfig) (V : s.gaugeConfig) (ha : agreesIn d U V) :
      bridgeRow d r.geometry.n s.geometry.n (v r U) = v s V
  exterior {d : ℕ} {P : BoxTest} (hP : boxTest d P)
      (r s : FixedRegulator) (hr : 2*d < r.geometry.n) (hs : 2*d < s.geometry.n)
      (U : r.gaugeConfig) (V : s.gaugeConfig) (ha : agreesIn d U V) :
      ExteriorAlgebra.map (bridgeRow d r.geometry.n s.geometry.n) (P r U) = P s V
  recover {d : ℕ} {P : BoxTest} (hP : boxTest d P)
      (r s : FixedRegulator) (hr : 2*d < r.geometry.n) (hs : 2*d < s.geometry.n)
      (U : r.gaugeConfig) (V : s.gaugeConfig) (ha : agreesIn d U V) :
      ExteriorAlgebra.map (bridgeRow d s.geometry.n r.geometry.n)
        (ExteriorAlgebra.map (bridgeRow d r.geometry.n s.geometry.n) (P r U)) = P r U
  contact {d : ℕ} {u v : BoxVector} (h : boxVector d u) (g : boxVector d v) :
      cylinder d (fun r U => contactForm r.geometry.n (u r U) (v r U))
  ordered {d : ℕ} {X Y : BoxTest} (h : boxTest d X) (g : boxTest d Y) : boxTest d (X*Y)
  translated {d : ℕ} {X : BoxTest} {b : ℕ} {y : CoverSite} (h : boxTest d X) (hy : inCube b y) :
      boxTest (d+b) (fun r => moveSource r (Torus.translate y) (X r))
  time {d : ℕ} {X : BoxTest} (h : boxTest d X) (s : ℤ) :
      boxTest (d+s.natAbs) (fun r => timeShift r s (X r))
  reflection {d : ℕ} {X : BoxTest} (h : boxTest d X) :
      boxTest (d+1) (fun r => reflected r (X r))
  words {d : ℕ} {b : ℕ} {k : ℕ} (F : Fin k → BoxTest) (t : Fin k → ℤ)
      (hf : ∀ i, boxTest d (F i)) (ht : ∀ i, (t i).natAbs ≤ b) :
      boxTest (d+b) (fun r => timeWord r (fun j => F j r) t)
  chart_change {d : ℕ} {X : BoxTest} (h : boxTest d X) (z : ℂ) :
      boxTest d (fun r => chart r z (X r))
  product {d : ℕ} {X Y : BoxTest} (h : boxTest d X) (g : boxTest d Y) :
      boxTest d (fun r => composeChart r (X r) (Y r))
  reflected_product {d : ℕ} {X Y : BoxTest} (h : boxTest d X) (g : boxTest d Y) :
      boxTest (d+1) (fun r => composeChart r (reflected r (X r)) (Y r))
  wick_bridge {d : ℕ} {X : BoxTest} (h : boxTest d X) (z : ℂ)
      (r s : FixedRegulator) (hr : 2*d < r.geometry.n) (hs : 2*d < s.geometry.n)
      (U : r.gaugeConfig) (V : s.gaugeConfig) (ha : agreesIn d U V) :
      ExteriorAlgebra.map (bridgeRow d r.geometry.n s.geometry.n)
          (wick r.geometry.n z (X r U)) =
        wick s.geometry.n z
          (ExteriorAlgebra.map (bridgeRow d r.geometry.n s.geometry.n) (X r U))
  pair_bridge {d : ℕ} {X Y : BoxTest} (h : boxTest d X) (g : boxTest d Y)
      (r s : FixedRegulator) (hr : 2*(d+1) < r.geometry.n) (hs : 2*(d+1) < s.geometry.n)
      (U : r.gaugeConfig) (V : s.gaugeConfig) (ha : agreesIn (d+1) U V) :
      ExteriorAlgebra.map (bridgeRow (d+1) r.geometry.n s.geometry.n)
          (composeChart r (reflected r (X r)) (Y r) U) =
        composeChart s (reflected s (X s)) (Y s) V
  hopping :
      boxRange 1 (fun _ U => wilsonH U)
  polynomial (k : ℕ) :
      boxRange (1+2*k) (fun _ U => partialOverlap k U)
  source {d : ℕ} {X : BoxTest} (h : boxTest d X) (k : ℕ) :
      boxTest (d+(1+2*k)) (fun r => dressSource r (partialOverlap k) (X r))

end XuGap.Su2Construction
end
