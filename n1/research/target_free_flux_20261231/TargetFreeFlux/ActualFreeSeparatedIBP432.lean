import TargetFreeFlux.FreeCalibrationBase
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Native source of the physical test-derivative minus sign.
The singular Gaussian kernel is differentiable only off the
coincidence set; compact separated test support lies there.
No extension of a coincident kernel is assumed. -/
namespace ChargeCalibration
open GoT LatticeGap Set MeasureTheory
open scoped ContDiff
noncomputable section

theorem compact_product_integrable (f : Test) (K : E4→ℂ)
    (hf : HasCompactSupport f) (hK : ContinuousOn K (tsupport f)) :
    Integrable (fun x=>f x*K x) := by
  have hs : Function.support (fun x=>f x*K x) ⊆ tsupport f := by
    intro x hx
    apply subset_closure
    by_contra he
    apply hx
    have hfx : f x = 0 := Function.notMem_support.mp he
    simp [hfx]
  exact (integrableOn_iff_integrable_of_support_subset hs).mp
    ((f.continuous.continuousOn.mul hK).integrableOn_compact hf)

theorem compact_product_derivative_integrable (f : Test) (K : E4→ℂ)
    (hf : HasCompactSupport f) (hK : ContinuousOn K (tsupport f)) (μ : Fin 4) :
    Integrable (fun x=>profile [μ] f x*K x) := by
  have hcomp : HasCompactSupport (profile [μ] f) :=
    hf.of_isClosed_subset (isClosed_tsupport _) (ordinary_profile_support μ f)
  exact compact_product_integrable _ K hcomp (hK.mono (ordinary_profile_support μ f))

theorem separated_IBP (f : Test) (K : E4→ℂ)
    (hf : HasCompactSupport f) (s : Set E4) (hs : IsOpen s)
    (hfs : tsupport f⊆s) (hK : ContDiffOn ℝ ∞ K s) (μ : Fin 4) :
    (∫ x, profile [μ] f x*K x) =
      -(∫ x, f x * fderiv ℝ K x (EuclideanSpace.single (μ+1) 1)) := by
  let v : E4 := EuclideanSpace.single (μ+1) 1
  have hfd : ContinuousOn (fun x=>fderiv ℝ K x v) s :=
    (hK.continuousOn_fderiv_of_isOpen hs (by simp)).clm_apply continuousOn_const
  have h1 : Integrable (fun x=>fderiv ℝ (f : E4→ℂ) x v*K x) := by
    convert compact_product_derivative_integrable f K hf (hK.continuousOn.mono hfs) μ using 1
    funext x
    rw [ordinary_profile_apply]
  have h2 := compact_product_integrable f (fun x=>fderiv ℝ K x v) hf (hfd.mono hfs)
  have h3 := compact_product_integrable f K hf (hK.continuousOn.mono hfs)
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (fun _ _ => f.differentiableAt)
    (fun _ hx => (hK.contDiffAt (hs.mem_nhds (hfs hx))).differentiableAt (by simp))
  simp_rw [ordinary_profile_apply]
  rw [he,neg_neg]

/-- Concrete covariance difference x−y with y in separated second
support. The derivative on the first variable is exactly derivative
of the difference, not a second-variable sign. -/
theorem difference_IBP (f : Test) (hf : HasCompactSupport f)
    (K : E4→ℂ) (hK : ContDiffOn ℝ ∞ K {x | x≠0})
    (y : E4) (hy : y∉tsupport f) (μ : Fin 4) :
    (∫ x, profile [μ] f x*K (x-y)) =
      -(∫ x, f x * fderiv ℝ K (x-y) (EuclideanSpace.single (μ+1) 1)) := by
  let s : Set E4 := {x | x≠y}
  have hs : IsOpen s := isClosed_singleton.isOpen_compl
  have hfs : tsupport f⊆s := by
    intro x hx hxy
    exact hy (hxy ▸ hx)
  have hk : ContDiffOn ℝ ∞ (fun x=>K (x-y)) s :=
    hK.comp (contDiff_id.sub contDiff_const).contDiffOn
      (fun x hx => sub_ne_zero.mpr hx)
  simpa only [fderiv_comp_sub] using separated_IBP f (fun x=>K (x-y)) hf s hs hfs hk μ

end
end ChargeCalibration


namespace ChargeCalibration
open GoT LatticeGap Set MeasureTheory
open scoped ContDiff
noncomputable section

/-- Product integration and the actual probability difference
law give the integrated ordinary derivative on the first test.
Both scalar products have compact separated support in the
application. The explicit integrability clauses keep the
product/Fubini proof honest, not a distribution at coincidence. -/
theorem derivative_difference_smear (p : ActualFreePair) (K : E4→ℂ)
    (hsep : Disjoint (tsupport p.g) (tsupport p.gp))
    (hK : ContDiffOn ℝ ∞ K {x | x≠0}) (μ : Fin 4)
    (D : E4→ℂ) (hD : ∀ x, D x=fderiv ℝ K x (EuclideanSpace.single (μ+1) 1))
    (hmeas : Measurable D) (hi : Integrable D p.separation.law)
    (h1 : Integrable (fun xy : E4×E4=>profile [μ] p.g xy.1*p.gp xy.2*K (xy.1-xy.2)))
    (h2 : Integrable (fun xy : E4×E4=>p.g xy.1*p.gp xy.2*D (xy.1-xy.2))) :
    (∫ xy : E4×E4, profile [μ] p.g xy.1*p.gp xy.2*K (xy.1-xy.2)) =
      -(∫ x, D x ∂p.separation.law) := by
  have hprod :
      (∫ xy : E4×E4, profile [μ] p.g xy.1*p.gp xy.2*K (xy.1-xy.2)) =
      -(∫ xy : E4×E4, p.g xy.1*p.gp xy.2*D (xy.1-xy.2)) := by
    rw [Measure.volume_eq_prod] at h1 h2 ⊢
    rw [integral_prod_symm _ h1,integral_prod_symm _ h2,←integral_neg]
    apply integral_congr_ae
    filter_upwards [] with y
    simp only [mul_comm _ (p.gp y),mul_assoc,integral_const_mul,←mul_neg]
    by_cases hy : p.gp y=0
    · simp [hy]
    have hys : y∈tsupport p.gp := subset_closure hy
    have hyn : y∉tsupport p.g := fun hx=>Set.disjoint_left.mp hsep hx hys
    simp_rw [hD]
    rw [difference_IBP p.g p.compact.1 K hK y hyn μ]
  rw [hprod,differenceLaw_integral p D hmeas hi]
  rw [Measure.volume_eq_prod] at h2 ⊢
  rw [integral_prod _ h2]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  have hg : (p.g x : ℂ) = (p.g x).re := by
    apply Complex.ext <;> simp [p.real_g]
  have hgp (y : E4) : (p.gp y : ℂ) = (p.gp y).re := by
    apply Complex.ext <;> simp [p.real_gp]
  have hinner : (∫ y : E4, p.g x * (p.gp y * D (x - y))) =
      (p.g x).re • ∫ y : E4, (p.gp y).re • D (x - y) := by
    rw [integral_const_mul, hg, ← Complex.real_smul]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with y
    conv_lhs => rw [hgp y, ← Complex.real_smul]
  simpa only [mul_assoc] using hinner

end
end ChargeCalibration


namespace ChargeCalibration
open GoT LatticeGap Set MeasureTheory
open scoped ContDiff
noncomputable section

theorem separated_difference_integrable (f g : Test)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (hsep : Disjoint (tsupport f) (tsupport g)) (K : E4→ℂ)
    (hK : ContinuousOn K {z | z≠0}) :
    Integrable (fun xy : E4×E4=>f xy.1*g xy.2*K (xy.1-xy.2)) := by
  let S := (tsupport f)×ˢ(tsupport g)
  have hS : IsCompact S := hf.prod hg
  have hs : Function.support (fun xy : E4×E4=>f xy.1*g xy.2*K (xy.1-xy.2))⊆S := by
    intro xy hx
    refine ⟨subset_closure ?_,subset_closure ?_⟩
    · intro hf
      apply hx
      simp [hf]
    · intro hg
      apply hx
      simp [hg]
  have hdiff : MapsTo (fun xy:E4×E4=>xy.1-xy.2) S {z | z≠0} := by
    intro xy h
    exact sub_ne_zero.mpr fun e=>Set.disjoint_left.mp hsep h.1 (e ▸ h.2)
  have hc : ContinuousOn (fun xy : E4×E4=>f xy.1*g xy.2*K (xy.1-xy.2)) S :=
    ((f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)).continuousOn.mul
      (hK.comp (continuous_fst.sub continuous_snd).continuousOn hdiff)
  exact (integrableOn_iff_integrable_of_support_subset hs).mp (hc.integrableOn_compact hS)

end
end ChargeCalibration

