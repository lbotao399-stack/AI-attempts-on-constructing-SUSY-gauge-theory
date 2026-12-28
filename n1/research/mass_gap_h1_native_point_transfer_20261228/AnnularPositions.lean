import D4Bridge.AnnularMeasurement

/-! An integration by parts on the fixed annulus cancels the Wick phase from the measured position derivative. One factor of the physical radius remains. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped Classical ComplexConjugate ContDiff ENat

set_option synthInstance.maxHeartbeats 180000


variable {I V : Type} [AddCommGroup V] [Module ℂ V] {A₀ : SiteData I V}
    {i : I} {r : ℝ} {x : Momentum}
variable {s : ℕ → ℝ} {P₀ : Separated I V} {y : V}
def shapeAxis (j : Fin 4) : Module.End ℂ AnnularShape :=
  (shapePartial (euclidAxis j)).restrict (p := fixedAnnulus) (q := fixedAnnulus)
    (fun _ h => shape_annulus_deriv _ h)

def wickAxis (j : Fin 4) : Module.End ℂ AnnularShape := (wickPhase j)⁻¹ • shapeAxis j

theorem integral_axis {Q : Fin 4 → Module.End ℂ V} (d : A₀.positionLaw Q)
    (a : siteFits A₀ i r) (h : AnnularShape) (v y : V) (j : Fin 4) :
    (r:ℂ) * shapeReading A₀ i r y h (Q j v) = -shapeReading A₀ i r y (wickAxis j h) v := by
  have e := shape_parts (v := euclidAxis j) (g := fun x =>
      (r:ℂ) * (wickPhase j * siteResponse A₀ i r (Q j v) y x))
    h.property (response_diff a v y)
    (fun x b => ((response_diff a (Q j v) y x b).const_mul _).const_mul _)
    (fun _ b => response_derivative d a v y j b)
  have l : (r:ℂ) * (wickPhase j * shapeReading A₀ i r y h (Q j v)) =
      -shapeReading A₀ i r y (shapeAxis j h) v := by
    rw [shape_read a,shape_read a,← integral_const_mul,← integral_const_mul]
    simp_rw [mul_left_comm (h.val.val _) (r:ℂ), mul_left_comm (h.val.val _) (wickPhase j)] at e
    exact e
  have hz : wickPhase j ≠ 0 := by
    unfold wickPhase
    split <;> simp
  rw [wickAxis,LinearMap.smul_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,← mul_neg,← l,
    mul_left_comm,inv_mul_cancel_left₀ hz]

theorem position_parts {Q : Fin 4 → Module.End ℂ V} (d : A₀.positionLaw Q)
    (pos : ∀ n, 0 < s n) (hs : Tendsto s atTop (𝓝 0)) (y : V) (j : Fin 4) :
    scaledParts (fun n => (s n : ℂ)) (annularMeasurement A₀ s y) (Q j) (wickAxis j) := by
  intro h v i
  filter_upwards [fits_eventually A₀ i pos hs] with n a
  rw [annular_read,annular_read,mul_left_comm,integral_axis d a,mul_neg]

#print axioms XuGap.NativeSchwartz.shapeAxis
#print axioms XuGap.NativeSchwartz.wickAxis
#print axioms XuGap.NativeSchwartz.integral_axis
#print axioms XuGap.NativeSchwartz.position_parts
end XuGap.NativeSchwartz
