import XuGap.ActualCoordinateProjection
import XuGap.ActualTestLocal
noncomputable section
open Set Metric
open scoped SchwartzMap
namespace XuGap

def actualShift (z : FourMomentum) (f : 𝓢(Momentum,ℂ)) :=
  actualTestShift (jointVector z) f

def actualTimeShift (t : ℝ) (f : 𝓢(Momentum,ℂ)) :=
  actualShift (t • coordinateAxis 0) f

theorem actualTimeShift_eq (t : ℝ) (f : 𝓢(Momentum,ℂ)) :
    actualTimeShift t f=actualTestShift (t • actualTimeAxis) f := by
  unfold actualTimeShift actualShift actualTimeAxis
  rw [map_smul]

theorem actualTimeShift_zero (f : 𝓢(Momentum,ℂ)) : actualTimeShift 0 f=f := by
  ext x
  rw [actualTimeShift_eq,zero_smul,actualTestShift_apply,sub_zero]

theorem actualTimeShift_add (s t : ℝ) (f : 𝓢(Momentum,ℂ)) :
    actualTimeShift s (actualTimeShift t f)=actualTimeShift (s+t) f := by
  simp only [actualTimeShift_eq,actualTestShift_add,add_smul]

def actualTimeTests (t r : ℝ) : Submodule ℂ 𝓢(Momentum,ℂ) :=
  actualTestsIn (actualTimeProjection ⁻¹' ball t r)

def actualSpatialTests (c : Momentum) (r : ℝ) : Submodule ℂ 𝓢(Momentum,ℂ) :=
  actualTestsIn (actualSpaceProjection ⁻¹' ball c r)

theorem actualTimeShift_time_mem {t r s : ℝ} (f : 𝓢(Momentum,ℂ))
    (hf : f∈actualTimeTests t r) : actualTimeShift s f∈actualTimeTests (s+t) r := by
  change Function.support ⇑(actualTimeShift s f) ⊆ _
  rw [actualTimeShift_eq,actualTestShift_support]
  rintro x ⟨y,hy,rfl⟩
  have hh := hf hy
  change actualTimeProjection y ∈ ball t r at hh
  change actualTimeProjection (s • actualTimeAxis+y) ∈ ball (s+t) r
  rw [map_add,map_smul,actualTimeProjection_axis,smul_eq_mul,mul_one]
  simpa [mem_ball,dist_eq_norm] using hh

theorem actualTimeShift_space_mem {c : Momentum} {r s : ℝ} (f : 𝓢(Momentum,ℂ))
    (hf : f∈actualSpatialTests c r) : actualTimeShift s f∈actualSpatialTests c r := by
  change Function.support ⇑(actualTimeShift s f) ⊆ _
  rw [actualTimeShift_eq,actualTestShift_support]
  rintro x ⟨y,hy,rfl⟩
  have hh := hf hy
  change actualSpaceProjection y ∈ ball c r at hh
  change actualSpaceProjection (s • actualTimeAxis+y) ∈ ball c r
  simpa [map_add,map_smul,actualSpaceProjection_axis] using hh

#print axioms XuGap.actualTimeShift_eq
#print axioms XuGap.actualTimeShift_zero
#print axioms XuGap.actualTimeShift_add
#print axioms XuGap.actualTimeShift_time_mem
#print axioms XuGap.actualTimeShift_space_mem
end XuGap
