import MeshSample

/-!
# Exact pointwise brackets on both sides of every periodic profile
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open Filter Topology MeasureTheory Real
open scoped ContDiff
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {ρ : ℝ} {K : ℕ} {x y : MagCoord}
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
variable {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

set_option synthInstance.maxHeartbeats 200000
open scoped Classical
variable [NeZero n] {m : ℕ} {s t r : ℝ}
open Metric
variable {f g : MagCoord → ℝ}

variable (P : Sampler f) (B : Bool)

omit [NeZero n] in
theorem sampler_positive (a : ∀ x, 0 ≤ f x) (u : FlatSite n) :
    0 ≤ P.coeff B u := a _

theorem sampler_nonneg (h : 2 < n) (a : ∀ x, 0 ≤ f x) (y : MagCoord) :
    0 ≤ P.read B n y :=
  interpolate_nonneg h (sampler_positive P B a) y

theorem below_test (h : 2 < n) (p : isPeriodic f) (y : MagCoord) :
    P.read false n y ≤ f y := by
  suffices P.read false n y ≤ ∑ u : FlatSite n, f y * meshCell n (meshPoint u) y by
    simpa only [←mul_sum,mesh_sum h,mul_one] using this
  apply sum_le_sum
  intro u _
  by_cases b : meshCell n (meshPoint u) y = 0
  · simp only [b,mul_zero,le_refl]
  obtain ⟨t,j,e⟩ := mesh_lift h p b
  exact mul_le_mul_of_nonneg_right (((P.low n _ ) j).trans_eq e) (mesh_nonneg h _ _)

theorem above_test (h : 2 < n) (p : isPeriodic f) (y : MagCoord) :
    f y ≤ P.read true n y := by
  suffices (∑ u : FlatSite n, f y * meshCell n (meshPoint u) y) ≤ P.read true n y by
    simpa only [←mul_sum,mesh_sum h,mul_one] using this
  apply sum_le_sum
  intro u _
  by_cases b : meshCell n (meshPoint u) y = 0
  · simp only [b,mul_zero,le_refl]
  obtain ⟨t,j,e⟩ := mesh_lift h p b
  exact mul_le_mul_of_nonneg_right (e.symm.trans_le ((P.high n _) j)) (mesh_nonneg h _ _)

theorem mesh_resolution :
    Tendsto (fun k : ℕ => ((k+3:ℕ):ℝ)⁻¹) atTop (𝓝 0) :=
  (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)).inv_tendsto_atTop

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.sampler_positive
#print axioms XuGap.MagneticGrid.sampler_nonneg
#print axioms XuGap.MagneticGrid.below_test
#print axioms XuGap.MagneticGrid.above_test
#print axioms XuGap.MagneticGrid.mesh_resolution
