import TargetReconstruction.ConservedFromBreaking.Nodes
import TargetReconstruction.Cutoff.Slot
import GoT.Lib.Deriv

namespace TargetReconstruction
open Complex Filter Paper
open scoped Topology SchwartzMap LineDeriv
noncomputable section

namespace DifferenceProof

variable {f : Test} {μ : Fin 4} {a : ℕ → ℝ} {q : ℕ → Test}

/-- For small steps both terms vanish off the compact set. -/
theorem supported {K : Set Space} (hK : IsCompact K) (hf : tsupport f ⊆ interior K)
    (ha : Tendsto a atTop (𝓝 0)) (hq : ∀ n, IsQuotient (a n) μ f (q n)) :
    ∀ᶠ n in atTop, tsupport (q n) ⊆ K := by
  have hc := hK.of_isClosed_subset (isClosed_tsupport _) (hf.trans interior_subset)
  obtain ⟨δ, hδ, hnear⟩ := hc.exists_thickening_subset_open isOpen_interior hf
  let e : Space := EuclideanSpace.single μ 1
  have hs : Tendsto (fun n => ‖a n • e‖) atTop (𝓝 0) := by
    simpa only [zero_smul, norm_zero] using (ha.smul (tendsto_const_nhds (x := e))).norm
  filter_upwards [hs.eventually (gt_mem_nhds hδ)] with n hn
  refine closure_minimal (Function.support_subset_iff'.mpr ?_) hK.isClosed
  intro x hx
  have h₁ : f x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (interior_subset (hf h))
  have h₂ : f (x + a n • e) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    apply hx
    refine interior_subset (hnear (Metric.mem_thickening_iff.mpr ⟨_, h, ?_⟩))
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left]
    exact hn
  rw [hq n x, h₂, h₁, sub_zero, mul_zero]

/-- The Taylor estimate for translation by the negative step gives convergence. -/
theorem tendsto (hp : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0))
    (hq : ∀ n, IsQuotient (a n) μ f (q n)) :
    Tendsto q atTop (𝓝 (∂_{(EuclideanSpace.single μ 1 : Space)} f)) := by
  let e : Space := EuclideanSpace.single μ 1
  have he (n : ℕ) :
      GoT.Deriv.tr ((-a n) • e) f - f + ((-a n : ℝ) : ℂ) • ∂_{e} f =
        (a n : ℂ) • (q n - ∂_{e} f) := by
    have hh : GoT.Deriv.tr ((-a n) • e) f - f = (a n : ℂ) • q n := by
      ext x
      change f (x - (-a n) • e) - f x = (a n : ℂ) * q n x
      rw [neg_smul, sub_neg_eq_add, hq n x, ← mul_assoc,
        mul_inv_cancel₀ (ofReal_ne_zero.mpr (hp n).ne'), one_mul]
    rw [hh, ofReal_neg, neg_smul, smul_sub, sub_eq_add_neg]
  refine ((schwartz_withSeminorms ℂ Space ℂ).tendsto_nhds _ _).mpr fun ⟨k, m⟩ ε hε => ?_
  obtain ⟨C, _, hC⟩ := GoT.Deriv.second k m f e
  have ht : Tendsto (fun n => C * a n) atTop (𝓝 0) := by
    simpa only [mul_zero] using ha.const_mul C
  filter_upwards [ha.eventually (gt_mem_nhds zero_lt_one), ht.eventually (gt_mem_nhds hε)]
    with n hn hsmall
  have habs : |-a n| = a n := (abs_neg _).trans (abs_of_pos (hp n))
  have h := hC (-a n) (by rw [habs]; exact hn.le)
  rw [he n, map_smul_eq_mul, norm_real, Real.norm_of_nonneg (hp n).le, habs] at h
  refine lt_of_le_of_lt ?_ hsmall
  apply le_of_mul_le_mul_left _ (hp n)
  exact h.trans_eq (by ring)

end DifferenceProof

/-- Pass to the limit along the difference quotients on the fixed support. -/
theorem differenceLimit : DifferenceLimit := by
  intro L S K f μ a q hK hf hL hp ha hq
  have hd := (SchwartzMap.tsupport_lineDerivOp_subset (EuclideanSpace.single μ 1 : Space) f).trans
    (hf.trans interior_subset)
  have h := slotNode K hK.isClosed L (fun g hg => ⟨S g, hL g hg⟩) q _
    (DifferenceProof.supported hK hf ha hq) hd (DifferenceProof.tendsto hp ha hq)
  simpa only [sub_add_cancel, zero_add] using h.add (hL _ hd)

end
end TargetReconstruction
