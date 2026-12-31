import ChargeLimit.DampedJets
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The fundamental theorem of calculus in a Schwartz space as tested
by a continuous linear functional. We use only scalar integration. -/
noncomputable section
open MeasureTheory Filter SchwartzKernel Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Tubes

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma continuous_sample (x : V) : Continuous (fun f : 𝓢(V,ℂ) => f x) := by
  let L : 𝓢(V,ℂ) →ₗ[ℂ] ℂ :=
    { toFun f := f x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (clmOf L 1 0 zero_le_one (fun f => by rw [one_mul]; exact norm_le_sn _ _ x)).continuous

lemma unit_interchange (G : ℝ → 𝓢(V,ℂ)) (hc : ContinuousOn G (Icc 0 1))
    (f : 𝓢(V,ℂ)) (hf : ∀ x, f x = ∫ t in (0:ℝ)..1, G t x)
    (F : 𝓢(V,ℂ) →L[ℂ] ℂ) :
    (∫ t in (0:ℝ)..1, F (G t)) = F f := by
  let H := IccExtend (zero_le_one : (0:ℝ) ≤ 1) ((Icc 0 1).restrict G)
  have hh : Continuous H := continuous_IccExtend_iff.mpr
    (continuousOn_iff_continuous_restrict.mp hc)
  have he (t) (ht : t ∈ uIcc (0:ℝ) 1) : H t = G t :=
    IccExtend_of_mem _ _ (by simpa [uIcc_of_le zero_le_one] using ht)
  have hg (x : V) : f x = ∫ t in (0:ℝ)..1, H t x := by
    rw [hf]
    exact intervalIntegral.integral_congr (fun t ht => by rw [he t ht])
  have hu : (∫ t in (0:ℝ)..1, F (G t)) = ∫ t in (0:ℝ)..1, F (H t) :=
    intervalIntegral.integral_congr (fun t ht => by rw [he t ht])
  rw [hu]
  simp_rw [intervalIntegral.integral_of_le zero_le_one] at hg ⊢
  exact integral_clm H hh f hg (fun m =>
    (((continuous_sn m).comp hh).intervalIntegrable 0 1).1) F

lemma unit_difference (G D : ℝ → 𝓢(V,ℂ)) (hc : ContinuousOn D (Icc 0 1))
    (hd : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, HasDerivAt (fun s => G s x) (D t x) t)
    (F : 𝓢(V,ℂ) →L[ℂ] ℂ) :
    F (G 1) - F (G 0) = ∫ t in (0:ℝ)..1, F (D t) := by
  rw [← map_sub]
  symm
  refine unit_interchange D hc _ (fun x => ?_) F
  rw [sub_apply]
  symm
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun s => G s x) (f':=fun s => D s x) ?_ ?_
  · rw [uIcc_of_le zero_le_one]
    exact fun t ht => hd t ht x
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (continuous_sample x).comp_continuousOn hc

end ChargeLimit.Tubes
