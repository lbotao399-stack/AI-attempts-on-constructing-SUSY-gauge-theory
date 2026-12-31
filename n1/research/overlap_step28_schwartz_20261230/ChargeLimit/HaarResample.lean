import ChargeLimit.HaarShear

/-! Resampling any set of distinct fine links from independent
normalized Haar leaves the gauge measure unchanged. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology
namespace ChargeLimit.Haar
variable {D E : Type}

variable [Fintype D] [Fintype E]

lemma right_random (g : Links D → Links E) (hg : Continuous g) :
    MeasurePreserving (fun z : Links E × Links D => z.1 * g z.2)
      ((law E).prod (law D)) (law E) := by
  have h := shear (fun _ : Links D => (1:Links E)) g continuous_const hg
  simp only [one_mul] at h
  exact measurePreserving_snd.comp (h.comp Measure.measurePreserving_swap)

lemma put_law (p : D ↪ E) :
    MeasurePreserving (fun z : Links E × Links D => put p z.1 z.2)
      ((law E).prod (law D)) (law E) := by
  have h := shear (fun U : Links E => U ∘ p) (fun _ => (1:Links D))
    (continuous_pi fun d => continuous_apply (p d)) continuous_const
  simp only [mul_one] at h
  refine descent h (put_continuous p).measurable ?_
  change MeasurePreserving (fun z : Links E × Links D => put p z.1 ((z.1 ∘ p) * z.2))
    ((law E).prod (law D)) (law E)
  simp only [put_mul]
  exact right_random (put p 1)
    ((put_continuous p).comp (continuous_const.prodMk continuous_id))

end ChargeLimit.Haar
