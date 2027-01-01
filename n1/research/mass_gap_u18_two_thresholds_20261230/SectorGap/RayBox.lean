import SectorGap.RayRadial
import SectorGap.Probe
import SectorGap.TurnBumps

/-!
# The normalized reading of one fixed pair of bumps

The functions are shrunk by the original dilation map, which has
no Jacobian in its definition. The product integration is on both
four-dimensional variables at once.
-/

noncomputable section
local instance (priority := 2000) measureRayBox : MeasurableSpace GoT.E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
open scoped Topology
open Filter MeasureTheory GoT LatticeGap

namespace SectorGap.AxisTest

open Profiles LatticeDag.FieldNodes LatticeDag.Charges LatticeDag.Decay
open SectorGap.Probe

def startTest (j) := test j (centre 0)
def endTest (j) := test j (centre 1)

theorem ordered : ∀ᶠ j in atTop, TimeOrdered ![startTest j,endTest j] := by
  filter_upwards [time (Point.axis_order zero_lt_one)] with j hj
  have e : ![startTest j,endTest j] = test j ∘ centre := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  exact hj

def magnify (G : Points) (V : Fin 2 → Label) (m : ℕ) (y : Pair) :=
  (radius m : ℂ)^6 * (m : ℂ)^2 * G 2 (radius m • y) V

variable {S : Schwinger} {G : Points} {o : Ops}

theorem scaled_integral (p : PointClauses S G o) (V W : Label) {j : ℕ}
    (ord : TimeOrdered ![startTest j,endTest j]) (m : ℕ) :
    (m : ℂ)^2 * Probe.pair S V W (startTest j) (endTest j) m =
      ∫ y, (prod centre j y : ℂ) * magnify G ![V,W] m y := by
  have eq : ![dilate (radius m) (startTest j),dilate (radius m) (endTest j)] =
      fun k => dilate (radius m) (test j (centre k)) := by
    funext k
    fin_cases k <;> rfl
  rw [Probe.pair,p.kernel _ _ _ (timeOrdered_dilate ord (positive m)),eq]
  simp only [dilate_apply (positive m).ne']
  exact change (fun y => G 2 y ![V,W]) centre j m (positive m)

theorem cont (p : PointClauses S G o) (V : Fin 2 → Label) (m : ℕ)
    {x : Pair} (hx : 0 < length x) : ContinuousAt (magnify G V m) x := by
  have pos : 0 < length (radius m • x) := by
    rw [length_smul (positive m)]
    exact mul_pos (positive m) hx
  have inj : {y : Pair | Function.Injective y} ∈ 𝓝 (radius m • x) :=
    ((continuous_length.tendsto _).eventually_const_lt pos).mono fun _ hy => distinct hy
  have c := (p.smooth 2 V).continuousOn.continuousAt inj
  exact continuousAt_const.mul (c.comp (continuous_const_smul (radius m)).continuousAt)

end SectorGap.AxisTest

#print axioms SectorGap.AxisTest.ordered
#print axioms SectorGap.AxisTest.scaled_integral
#print axioms SectorGap.AxisTest.cont
