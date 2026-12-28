import XuGap.LiftRay

/-!
# Strong measurability on a possibly nonseparable operator space

Each member of the approximating sequence is continuous in log radius.
Countable convergence on the open ray is enough.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H) {b c : ℝ} {m n : ℕ}
variable {S} {M : ℝ → ℝ → H →L[ℂ] H} {T : ℝ}
variable (A : ShortExpansion S M)

structure WeightedRay (A : ShortExpansion S M) where
  k : ℕ
  le : A.order ≤ k
  D : ℝ → H →L[ℂ] H
  meas : AEStronglyMeasurable D (volume.restrict (Ioi 0))
  reads : ∀ t, 0 ≤ t → ∀ c, 0 < c → S.restore k (D t) c = M c (-t)
  local_D : ∀ T, 0 ≤ T → IntegrableOn D (Ioc 0 T) volume

theorem AnnularCuts.measurable (h : AnnularCuts S M) (k : ℕ) {D : ℝ → H →L[ℂ] H}
    (e : ∀ t, 0 ≤ t → Tendsto (S.dampedCut k (fun c => M c (-t))) atTop (𝓝 (D t))) :
    AEStronglyMeasurable D (volume.restrict (Ioi 0)) := by
  apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
    (f := fun n t => S.dampedCut k (fun c => M c (-t)) n)
  · intro n
    exact ((S.lower k).continuous.comp
      ((h.cont (1+(n:ℝ)) (by positivity)).comp continuous_neg)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact e t (le_of_lt ht)

theorem ShortExpansion.weighted [CompleteSpace H] (h : AnnularCuts S M) :
    Nonempty (WeightedRay A) := by
  obtain ⟨k,hk,C,w⟩ := A.on_ray h
  choose! D hD r b using w
  have hd := h.measurable k hD
  refine ⟨k,hk,D,hd,r,fun T hT => ?_⟩
  have hC : IntegrableOn (fun _ => C) (Ioc 0 T) volume :=
    integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)
  refine (hC.add (A.sum_int k hT).norm).mono'
    (hd.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact b t ht.1.le

#print axioms XuGap.AnnularCuts.measurable
#print axioms XuGap.ShortExpansion.weighted

end XuGap
