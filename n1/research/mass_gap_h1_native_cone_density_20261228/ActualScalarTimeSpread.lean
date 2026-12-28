import XuGap.ActualCylinderMotion
import XuGap.ActualCylinderInvariant
import XuGap.ActualProjectionCut
import XuGap.ActualTestFunctional
noncomputable section
open Set Metric
open scoped SchwartzMap
namespace XuGap

theorem actualScalar_timeSpread (L : 𝓢(Momentum,ℂ) →L[ℂ] ℂ) (r : ℝ) (hr : 0<r)
    (hlocal : ∀ g∈actualTimeTests 0 (2*r) ⊓ actualSpatialTests 0 r, L g=0)
    (hprop : ∀ (g : 𝓢(Momentum,ℂ)), (∀ t : ℝ, -r<t → t<r → L (actualTimeShift t g)=0) →
      ∀ t : ℝ, L (actualTimeShift t g)=0) :
    ∀ f∈actualSpatialTests 0 r, L f=0 := by
  have hcompact (f : 𝓢(Momentum,ℂ)) (hf : f∈actualSpatialTests 0 r)
      (K : Set ℝ) (hK : IsCompact K) (ht : Function.support ⇑f ⊆ actualTimeProjection ⁻¹' K) :
      L f=0 := by
    have hpart := actualTest_cylinder_partition_invariant actualTimeProjection r hr (actualSpatialTests 0 r)
      (fun c b hb heq g hg => by
        intro x hx
        apply hg
        intro hz
        apply hx
        change g x*b x=0
        rw [hz,zero_mul]) K hK f hf ht
    have hvan : ∀ g ∈ (⋃ c : ℝ, (actualTestsIn (actualTimeProjection ⁻¹' ball c r) ⊓
        actualSpatialTests 0 r : Set 𝓢(Momentum,ℂ))), L g=0 := by
      intro g hg
      simp only [Set.mem_iUnion] at hg
      obtain ⟨c,hg⟩ := hg
      have hgt : g∈actualTimeTests c r := hg.1
      have hgs : g∈actualSpatialTests 0 r := hg.2
      let g0 := actualTimeShift (-c) g
      have hg0t : g0∈actualTimeTests 0 r := by
        simpa [g0] using actualTimeShift_time_mem (s:=-c) g hgt
      have hg0s : g0∈actualSpatialTests 0 r := actualTimeShift_space_mem g hgs
      have hz : ∀ t : ℝ, -r<t → t<r → L (actualTimeShift t g0)=0 := by
        intro t ht1 ht2
        apply hlocal
        constructor
        · have h := actualTimeShift_time_mem (s:=t) g0 hg0t
          intro x hx
          have hh := h hx
          change actualTimeProjection x∈ball (t+0) r at hh
          change actualTimeProjection x∈ball 0 (2*r)
          rw [mem_ball,dist_eq_norm,Real.norm_eq_abs,add_zero,abs_lt] at hh
          rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_lt]
          constructor <;> linarith [hh.1,hh.2]
        · exact actualTimeShift_space_mem g0 hg0s
      have hh := hprop g0 hz c
      simpa [g0,actualTimeShift_add,actualTimeShift_zero] using hh
    exact actualTestFunctional_zero_spanClosure L _ hvan f (subset_closure hpart)
  intro f hf
  apply actualTestFunctional_zero_of_limit L f (fun n => actualProjectionCut actualTimeProjection n f)
    (actualProjectionCut_tendsto actualTimeProjection f)
  intro n
  have hs := actualProjectionCut_support actualTimeProjection n f
  let K : Set ℝ := closedBall 0 (2*((n:ℝ)+1)*(1+‖actualTimeProjection‖))
  apply hcompact _ (fun x hx => hf (hs hx).1) K (isCompact_closedBall _ _)
  exact fun x hx => ball_subset_closedBall ((hs hx).2)

#print axioms XuGap.actualScalar_timeSpread
end XuGap
