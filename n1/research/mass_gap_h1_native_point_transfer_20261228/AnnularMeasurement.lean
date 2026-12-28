import D4Bridge.AnnularSites
import D4Bridge.AnnularCartan
import D4Bridge.FluxWard

/-! Integrate actual two-insertion values in unit coordinates. Outside the spectator's admissible interval the value is zero. Each fixed spectator eventually uses only the integral. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped Classical ComplexConjugate ContDiff ENat

set_option synthInstance.maxHeartbeats 180000


variable {I V : Type} [AddCommGroup V] [Module ℂ V] {A₀ : SiteData I V}
    {i : I} {r : ℝ} {x : Momentum}
def shapeReading (A₀ : SiteData I V) (i : I) (r : ℝ) (y : V) :
    AnnularShape →ₗ[ℂ] V →ₗ[ℂ] ℂ :=
  if a : siteFits A₀ i r then
    LinearMap.mk₂ ℂ (fun (h : AnnularShape) (v : V) =>
      ∫ x, h.val.val x * siteResponse A₀ i r v y x)
      (by
        intro h k v
        change (∫ x, (h.val.val x + k.val.val x) * _) = _
        simp only [add_mul]
        exact integral_add (shape_integrable h.property (response_diff a v y))
          (shape_integrable k.property (response_diff a v y)))
      (by
        intro c h v
        change (∫ x, (c * h.val.val x) * _) = c * _
        simp only [mul_assoc,integral_const_mul])
      (by
        intro h v w
        simp only [siteResponse,map_add,LinearMap.add_apply,mul_add]
        exact integral_add (shape_integrable h.property (response_diff a v y))
          (shape_integrable h.property (response_diff a w y)))
      (by
        intro c h v
        simp only [siteResponse,map_smul,LinearMap.smul_apply,smul_eq_mul]
        simp_rw [mul_left_comm (h.val.val _) c]
        rw [integral_const_mul])
  else 0

theorem shape_read (a : siteFits A₀ i r) (h : AnnularShape) (v y : V) :
    shapeReading A₀ i r y h v = ∫ x, h.val.val x * siteResponse A₀ i r v y x := by
  rw [shapeReading,dif_pos a]
  rfl

def annularMeasurement (A₀ : SiteData I V) (s : ℕ → ℝ) (y : V) :
    AnnularPair AnnularShape V I :=
  weightPair (fun n => (s n : ℂ)^4)
    (LinearMap.mk₂ ℂ (fun h v n k => shapeReading A₀ k (s n) y h v)
      (by intros; ext; simp) (by intros; ext; simp)
      (by intros; ext; simp) (by intros; ext; simp))

theorem annular_read (A₀ : SiteData I V) (s : ℕ → ℝ) (y : V) (h : AnnularShape)
    (v : V) (n : ℕ) (k : I) :
    annularMeasurement A₀ s y h v n k = (s n : ℂ)^4 * shapeReading A₀ k (s n) y h v :=
  rfl

#print axioms XuGap.NativeSchwartz.shapeReading
#print axioms XuGap.NativeSchwartz.shape_read
#print axioms XuGap.NativeSchwartz.annularMeasurement
#print axioms XuGap.NativeSchwartz.annular_read
end XuGap.NativeSchwartz
