import XuGap.DiscardMass

/-!
# Physical profile sum bounded by two continuous masses at every rank
-/

noncomputable section
open Matrix Module Finset
namespace XuGap

variable {n : ℕ} [NeZero n] {D K : CBlock (FullSlot n)}
    {I : Type} [Fintype I] [Nonempty I] [DecidableEq I] {f : I → BoxSite n → ℝ}
    {bad : I → Finset I}

omit [Nonempty I] in
theorem chargedOverlap.outside_off (h : chargedOverlap D) (hn : Even n)
    (hd : ¬pureQuartet D) (hf : TestPartition f)
    (hs : ∀ i j, j ∉ bad i → ∀ x, f i x * f j x = 0) :
    outsidePairs bad (fun i j => plusPairValue D (f i) (f j)) = 0 := by
  refine sum_eq_zero fun i _ => sum_eq_zero fun j hj => ?_
  exact h.profile_off hn hd ⟨hf.positive i,hf.positive j,hs i j (mem_compl.mp hj)⟩

theorem plusKernel.weighted_lower (k : plusKernel D K) (h : chargedOverlap D) (hn : Even n)
    (hd : finrank ℂ (LinearMap.ker D.mulVecLin) = 4) (hf : TestPartition f)
    (hs : ∀ i j, j ∉ bad i → ∀ x, f i x * f j x = 0) :
    2 * (fourDensity D - discardMax f bad D) ≤
    outsidePairs bad (fun i j => plusPairValue D (f i) (f j)) := by
  obtain ⟨hp,hm,hu,hb,_⟩ := k.coarse_exact h hd hf
  have hr := k.reduced_pos h hn
  have hi (i : I) : ∑ j ∈ bad i, boxWeight f (siteMass K) j ≤
      discardMax f bad D / reducedPf D K := by
    rw [le_div_iff₀ hr, ← k.discard_eq h hn hd]
    exact le_sup' (discardWeight D f bad) (mem_univ i)
  rw [k.partition_response h hn hd hf hs, k.density_eq h hn hd]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (retained_local_lower hp hm hu (fun i => (hb i).le) hi) hr.le)
  rw [mul_assoc,sub_mul,one_mul,div_mul_cancel₀ _ hr.ne']

theorem chargedOverlap.outside_range (h : chargedOverlap D) (hn : Even n)
    (hf : TestPartition f) (hs : ∀ i j, j ∉ bad i → ∀ x, f i x * f j x = 0) :
    2 * (fourDensity D - discardMax f bad D) ≤
    outsidePairs bad (fun i j => plusPairValue D (f i) (f j)) ∧
    outsidePairs bad (fun i j => plusPairValue D (f i) (f j)) ≤ 2 * fourDensity D := by
  by_cases hd : pureQuartet D
  · obtain ⟨K,k⟩ := hd.projection
    refine ⟨k.weighted_lower h hn hd.1 hf hs,?_⟩
    rw [k.density_eq h hn hd.1]
    exact (k.sum_range h hn hd.1 hf hs).2
  rw [h.four_off hn hd, h.discard_off hn hd, h.outside_off hn hd hf hs]
  simp

end XuGap

#print axioms XuGap.chargedOverlap.outside_off
#print axioms XuGap.plusKernel.weighted_lower
#print axioms XuGap.chargedOverlap.outside_range
