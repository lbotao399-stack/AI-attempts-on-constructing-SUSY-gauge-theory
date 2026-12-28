import XuGap.ActualCylinderPartition
import XuGap.ActualPartitionInvariant
noncomputable section
open Set Metric
open scoped SchwartzMap ContDiff ENat
namespace XuGap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem actualTest_cylinder_partition_invariant (P : Momentum →L[ℝ] E) (r : ℝ) (hr : 0<r)
    (V : Submodule ℂ 𝓢(Momentum,ℂ))
    (hV : ∀ (c : E) (b : Momentum → ℂ) (hb : b.HasTemperateGrowth),
      b=(fun x : Momentum => ((actualCylinderBump r hr c (P x) : ℝ) : ℂ)) →
      ∀ g∈V, SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) hb g∈V)
    (K : Set E) (hK : IsCompact K) (f : 𝓢(Momentum,ℂ)) (hfV : f∈V)
    (hf : Function.support ⇑f ⊆ P ⁻¹' K) :
    f ∈ Submodule.span ℂ (⋃ c : E, (actualTestsIn (P ⁻¹' ball c r) ⊓ V : Set 𝓢(Momentum,ℂ))) := by
  classical
  let b (c : E) (x : Momentum) : ℂ := ↑(actualCylinderBump r hr c (P x))
  have hall : K ⊆ ⋃ c : E, ball c (r/2) := fun x _ =>
    Set.mem_iUnion.2 ⟨x,mem_ball_self (by positivity)⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun c : E => ball c (r/2)) (fun _ => isOpen_ball) hall
  have hb (c : E) : (b c).HasTemperateGrowth :=
    actualCompactMultiplier_temperate P _ (Complex.ofRealCLM.contDiff.comp
      ((actualCylinderBump r hr c).contDiff (n:=⊤)))
      ((actualCylinderBump r hr c).hasCompactSupport.comp_left (g:=Complex.ofReal) (by simp))
  have hbs (c : E) : Function.support (b c) ⊆ P ⁻¹' ball c r := by
    intro x hx
    change P x∈ball c r
    have ht : P x∈Function.support (actualCylinderBump r hr c) := by
      intro h
      apply hx
      change (↑(actualCylinderBump r hr c (P x)) : ℂ)=0
      rw [h]; simp
    rwa [(actualCylinderBump r hr c).support_eq] at ht
  have hcover : ∀ x, f x≠0 → ∃ c ∈ s, b c x=1 := by
    intro x hx
    have H := hs (hf hx)
    simp only [Set.mem_iUnion] at H
    obtain ⟨c,hc,hxc⟩ := H
    refine ⟨c,hc,?_⟩
    change (↑(actualCylinderBump r hr c (P x)) : ℂ)=1
    rw [(actualCylinderBump r hr c).one_of_mem_closedBall (ball_subset_closedBall hxc)]
    simp
  apply Submodule.span_mono _ (actualTemperedTest_partition_invariant s (fun c => P ⁻¹' ball c r) b hb hbs V (fun c => hV c (b c) (hb c) rfl) f hfV hcover)
  intro g hg
  simp only [Set.mem_iUnion] at hg ⊢
  obtain ⟨c,_,hg⟩ := hg
  exact ⟨c,hg⟩


#print axioms XuGap.actualTest_cylinder_partition_invariant
end XuGap
