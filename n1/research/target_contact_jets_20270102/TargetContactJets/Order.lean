import TargetContactJets.Support

/-! A compact-set bound uses exactly the retained orders. No estimate for an untruncated infinite list of coefficients is needed. -/

namespace TargetContactJets
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
open TargetGradedClusters TargetPlaneJets
variable {ι : Type*} {d : ι → ℕ} {m : ℕ}
open Step16Joint
variable {n : ℕ}
def costJet (u : Data d) (i : ι) (h : ℤ) :=
  ∑ k ∈ Finset.range (h+1).toNat, ∑ a : Fin k → Fin (4*d i), ‖u ⟨i,k,a⟩‖

theorem sample_bound (u : Data d) (i : ι) (h : ℤ) (f : Local (d i) → ℂ)
    (x : Chart 4) {Y : ℝ}
    (a : ∀ k : ℕ, (k : ℤ) ≤ h → ‖iteratedFDeriv ℝ k f (together (d i) x)‖ ≤ Y) :
    ‖sample u i h f x‖ ≤ costJet u i h * Y := by
  unfold sample costJet
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [norm_mul,norm_div,norm_pow,Complex.norm_I,one_pow,div_one]
  refine mul_le_mul_of_nonneg_left (((iteratedFDeriv ℝ k f (together (d i) x)).le_opNorm
    (fun j => unitAxis (liftIndex (b j)))).trans ?_) (norm_nonneg _)
  simp only [unitAxis,Pi.norm_single,norm_one,Finset.prod_const_one,mul_one]
  rw [Finset.mem_range] at hk
  exact a k (by omega)

theorem order_bound (u : Data d) (i : ι) (h : ℤ) (f : Local (d i) → ℂ)
    {K : Set (Local (d i))} (w : IsCompact K) (s : tsupport f ⊆ K) {Y : ℝ}
    (a : ∀ (x : Chart 4) (k : ℕ), (k : ℤ) ≤ h →
      ‖iteratedFDeriv ℝ k f (together (d i) x)‖ ≤ Y) :
    ‖diagonal u i h f‖ ≤ costJet u i h * Y * volume.real (anchor (d i) '' K) := by
  have g := w.image (anchor_continuous (d i))
  have e : (anchor (d i) '' K).indicator (sample u i h f) = sample u i h f := by
    ext x
    by_cases t : x ∈ anchor (d i) '' K
    · exact Set.indicator_of_mem t _
    rw [Set.indicator_of_notMem t]
    exact (local_zero u i h fun b => t ⟨_,s b,anchor_project _ x⟩).symm
  refine Eq.trans_le ?_ (norm_setIntegral_le_of_norm_le_const g.measure_lt_top
    (fun x _ => sample_bound u i h f x (a x)))
  rw [← integral_indicator g.measurableSet,e,diagonal]

end
end TargetContactJets

#print axioms TargetContactJets.costJet
#print axioms TargetContactJets.sample_bound
#print axioms TargetContactJets.order_bound
