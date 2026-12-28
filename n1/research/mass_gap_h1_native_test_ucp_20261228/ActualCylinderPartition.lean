import XuGap.ActualTemperedTestPartition
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
noncomputable section
open Set Metric
open scoped SchwartzMap ContDiff ENat
namespace XuGap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem actualCompactMultiplier_temperate (P : Momentum →L[ℝ] E)
    (g : E → ℂ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    (g ∘ P).HasTemperateGrowth := by
  refine ⟨hg.comp P.contDiff,?_⟩
  intro n
  have hh : HasCompactSupport (fun x => ‖iteratedFDeriv ℝ n g x‖) :=
    (hc.iteratedFDeriv (𝕜:=ℝ) n).norm
  have hcont := (hg.continuous_iteratedFDeriv
    (show (n : WithTop ℕ∞)≤∞ from WithTop.coe_le_coe.mpr le_top)).norm
  obtain ⟨C,hC⟩ := hh.exists_bound_of_continuous hcont
  refine ⟨0,|C| * ‖P‖^n,fun x => ?_⟩
  rw [P.iteratedFDeriv_comp_right hg x (show (n : WithTop ℕ∞)≤∞ from WithTop.coe_le_coe.mpr le_top),pow_zero,mul_one]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact le_trans (le_trans (by simp) (hC (P x))) (le_abs_self _)

def actualCylinderBump (r : ℝ) (hr : 0<r) (c : E) : ContDiffBump c :=
  ⟨r/2,r,by positivity,by linarith⟩

theorem actualTest_cylinder_partition (P : Momentum →L[ℝ] E) (r : ℝ) (hr : 0<r)
    (K : Set E) (hK : IsCompact K) (f : 𝓢(Momentum,ℂ))
    (hf : Function.support ⇑f ⊆ P ⁻¹' K) :
    f ∈ Submodule.span ℂ (⋃ c : E, (actualTestsIn (P ⁻¹' ball c r) : Set 𝓢(Momentum,ℂ))) := by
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
  apply Submodule.span_mono _ (actualTemperedTest_partition s (fun c => P ⁻¹' ball c r) b hb hbs f hcover)
  intro g hg
  simp only [Set.mem_iUnion] at hg ⊢
  obtain ⟨c,_,hg⟩ := hg
  exact ⟨c,hg⟩

#print axioms XuGap.actualCompactMultiplier_temperate
#print axioms XuGap.actualTest_cylinder_partition
end XuGap
