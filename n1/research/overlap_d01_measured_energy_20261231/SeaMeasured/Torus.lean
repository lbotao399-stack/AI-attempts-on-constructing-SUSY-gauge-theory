import SeaMeasured.Box
import SeaMeasured.Price
import SeaMeasured.Passage
import SeaMeasured.Segments

/-! A single path type at one width on the native four dimensional periodic lattice. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMeasured

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
variable (r : FixedRegulator) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable (U : Ω → r.gaugeConfig) {ι : Type*} (I : Finset ι)
variable (F : ι → Ω → Row r.geometry.n) (z : ι → ℝ)
variable {f h : Ω → Row r.geometry.n} {t y : ℝ}
variable (law : MeasurePreserving U μ (linkMeasure r.geometry.n))
variable {κ : Type*} (o : ι → κ) (near : ι → ι → Prop)
variable {A B J M N : ℝ}
variable {τ K w C P : ℝ}
variable (i : Fin 4) (e : ι → Route r.geometry.n)
def routePrice (r : FixedRegulator) (b : ℕ) (K C : ℝ) :=
  pathPrice r ((2*(b:ℝ)+1)^4) 3 K ((periodOf r)^4) C

include law in
theorem torus {b : ℕ} (tips : UniqueTips I e)
    (d : Distant r μ U I (neighbours e b) i e (probe r τ)
      (C * r.spacing ^ 8 * SeaZero.volume r (probe r τ)))
    (hz : ∀ j ∈ I, 0 ≤ z j) (q : (∑ j ∈ I, z j ^ 2) ≤ r.spacing)
    (hu : probeMass r τ ≤ 1) (hb : Budget r (probeMass r τ) (costAt K w τ))
    (hK : 0 ≤ K) (hw : w ≤ Real.exp (-2*τ)) (hc : 0 ≤ C)
    (h : r.spacing ^ 2 * Real.exp τ ≤ 1) :
    Price r μ U (probe r τ) (cluster r I (pathsOn r U i e) z)
      (r.spacing * routePrice r b K C) := by
  exact traversal r μ U I z law _ i e (geometry I e b tips) d hz q hu hb hK hw
    (by positivity) (by positivity) hc (by rw [periodOf,mul_pow]) h

theorem window_power {X : ℝ} (hx : 1 ≤ X) :
    (2*(↑(100*⌈X^7⌉₊ : ℕ):ℝ) + 1)^4 ≤ 401^4 * X^28 := by
  have h := zero_le_one.trans hx
  have d := Nat.ceil_lt_add_one (pow_nonneg h 7)
  have e := one_le_pow₀ (n:=7) hx
  rw [show 28 = 7 * 4 by decide, pow_mul,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  linarith only [d,e]

#print axioms XuGap.SeaMeasured.routePrice
#print axioms XuGap.SeaMeasured.torus
#print axioms XuGap.SeaMeasured.window_power

end XuGap.SeaMeasured
