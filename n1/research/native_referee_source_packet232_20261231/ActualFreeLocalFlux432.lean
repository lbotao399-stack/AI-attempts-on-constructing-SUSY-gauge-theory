import ActualFreeSConservation432
import ActualFreeChargeRows432
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Localized separated free current flux. Cutoff independence
is proved with derivatives of the actual source profiles, before
reducing to a radial test centered on the active insertion.
The massless kernels need not be defined on coincidences. -/
namespace ChargeCalibration
open GoT LatticeGap MeasureTheory Set
open scoped BigOperators ContDiff Matrix
noncomputable section

def localFlux (f : Test) (K : Fin 4→E4→ℂ) : ℂ :=
  ∑ μ : Fin 4,∫ x, profile [μ] f x*K μ x

/-- If a compact test vanishes in neighborhoods of all insertion
points, its flux against a smooth conserved kernel is zero.
This follows from actual separated integration by parts, not
infinite radius or Q-domain assumptions. -/
theorem localFlux_zero (f : Test) (K : Fin 4→E4→ℂ)
    (hf : HasCompactSupport f) (s : Set E4) (hs : IsOpen s)
    (hfs : tsupport f⊆s) (hK : ∀ μ,ContDiffOn ℝ ∞ (K μ) s)
    (hdiv : ∀ x∈s, (∑ μ,fderiv ℝ (K μ) x (EuclideanSpace.single (μ+1) 1))=0) :
    localFlux f K=0 := by
  unfold localFlux
  simp_rw [separated_IBP f _ hf s hs hfs (hK _) _]
  rw [Finset.sum_neg_distrib,←integral_finset_sum]
  · rw [show (∫ x, ∑ μ : Fin 4, f x*fderiv ℝ (K μ) x
          (EuclideanSpace.single (μ+1) 1))=0 from by
      calc
        _ = ∫ x, (0:ℂ) := by
          apply integral_congr_ae
          filter_upwards [] with x
          by_cases hx : x∈tsupport f
          · rw [←Finset.mul_sum,hdiv x (hfs hx),mul_zero]
          · have hz : f x=0 := by
              by_contra ne; exact hx (subset_closure ne)
            simp [hz]
        _ = 0 := integral_zero _ _]
    simp
  · intro μ _
    apply compact_product_integrable f _ hf
    exact ((hK μ).continuousOn_fderiv_of_isOpen hs (by simp)).clm_apply
      continuousOn_const |>.mono hfs

theorem localFlux_sub (f g : Test) (K : Fin 4→E4→ℂ)
    (hf : ∀ μ,Integrable (fun x=>profile [μ] f x*K μ x))
    (hg : ∀ μ,Integrable (fun x=>profile [μ] g x*K μ x)) :
    localFlux (f-g) K=localFlux f K-localFlux g K := by
  unfold localFlux
  simp only [profile,List.foldr_cons,List.foldr_nil,map_sub,SchwartzMap.sub_apply,sub_mul]
  rw [Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro μ _
  exact integral_sub (hf μ) (hg μ)

/-- Two plateau cutoffs for the same active insertion, both zero
near every spectator, give the same flux: their difference sees
only the separated conserved kernel. -/
theorem localFlux_cutoff_independent (f g : Test) (K : Fin 4→E4→ℂ)
    (hf : ∀ μ,Integrable (fun x=>profile [μ] f x*K μ x))
    (hg : ∀ μ,Integrable (fun x=>profile [μ] g x*K μ x))
    (hfg : HasCompactSupport (f-g)) (s : Set E4) (hs : IsOpen s)
    (hfs : tsupport (f-g)⊆s) (hK : ∀ μ,ContDiffOn ℝ ∞ (K μ) s)
    (hdiv : ∀ x∈s,(∑ μ,fderiv ℝ (K μ) x (EuclideanSpace.single (μ+1) 1))=0) :
    localFlux f K=localFlux g K := by
  apply sub_eq_zero.mp
  rw [←localFlux_sub f g K hf hg]
  exact localFlux_zero (f-g) K hfg s hs hfs hK hdiv

end
end ChargeCalibration

#print axioms ChargeCalibration.localFlux_zero
#print axioms ChargeCalibration.localFlux_cutoff_independent
