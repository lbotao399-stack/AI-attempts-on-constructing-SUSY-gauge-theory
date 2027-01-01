import SparseRunning.Time

/-! The sampled equation has a geometrically decaying remainder. Adapted from the continuous part of Flow.no_log. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow

namespace SparseRunning

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {γ C h : ℝ} {F E : ℝ → V}

theorem sampled [CompleteSpace V] (M : V →L[ℂ] V) (p : 0 < h) (g : 0 < γ)
    (hE : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖E r‖ ≤ C * r ^ γ)
    (hF : ∀ᶠ r in 𝓝[>] (0 : ℝ), HasDerivAt F ((r⁻¹ : ℝ) • (M (F r) + E r)) r) :
    ∃ A : V →L[ℂ] V, Small fun m => F (radius h (m+1)) - A (F (radius h m)) := by
  obtain ⟨R,r,t⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hE.and hF)
  change 0 < R at r
  obtain ⟨A,K,k,step⟩ := exists_step (h • M)
  refine ⟨A,finish_prefix (C := K * (h * C)) (Real.exp_pos (-(h*γ)))
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos p g))) ?_⟩
  filter_upwards [(radius_zero p).eventually
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds r))] with m hm
  have k0 (s : ℝ) (hs : s ≤ -(m:ℝ)) := time_change M p (F := F) (E := E)
    (γ := γ) (C := C) (R := R) (fun _ h => t h)
    (lt_of_le_of_lt (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs p.le)) hm)
  have C0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans
    (t (show radius h m ∈ Ioo 0 R from ⟨radius_pos _ _,hm⟩)).1)
    (Real.rpow_pos_of_pos (radius_pos _ _) _)
  have z := step (fun s => F (Real.exp (h*s))) (fun s => h • E (Real.exp (h*s)))
    (-(m:ℝ)) (h * C * Real.exp ((h*γ)* -(m:ℝ))) (fun s hs => (k0 s hs).1)
      (fun s hs => (k0 s hs).2.trans (by gcongr))
  simp only [radius, Nat.cast_add, Nat.cast_one, neg_add, ← sub_eq_add_neg]
  rw [← Real.exp_nat_mul, mul_assoc K, show (m:ℝ) * -(h*γ) = (h*γ)* -(m:ℝ) by ring]
  exact z

end SparseRunning

#print axioms SparseRunning.sampled
