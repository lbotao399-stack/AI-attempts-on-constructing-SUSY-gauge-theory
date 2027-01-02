import SelectedSector.FluxPrefix

/-! A lower estimate at each fixed real coupling for all sufficiently
late cutoffs is enough. Its size and starting cutoff may vary with the
coupling. Compactness applies after the finite prefix is filled. -/
noncomputable section
open Set Filter Topology MeasureTheory LatticeGap LatticeDag.Energy
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
variable {fam : CouplingFamily} {S : Disk fam} {k i N : ℕ}

theorem finite_local_uniform {ι : Type*} {l : Filter ι} {T : Set ℝ}
    (c : IsCompact T) {p : ι → ℝ → Prop}
    (h : ∀ x ∈ T, ∃ t ∈ 𝓝[T] x, ∀ᶠ j in l, ∀ y ∈ t, p j y) :
    ∀ᶠ j in l, ∀ x ∈ T, p j x := by
  refine c.induction_on (p := fun t => ∀ᶠ j in l, ∀ x ∈ t, p j x)
    (by simp) (fun _ _ sub ht => ht.mono fun _ hj x hx => hj x (sub hx)) ?_ h
  intro s t hs ht
  filter_upwards [hs,ht] with j a b y hy
  exact hy.elim (a y) (b y)

theorem small_boxes_iff_pointwise (size : PartitionSize S) :
    SmallBoxes S k ↔ ∀ i < k, ∀ x ∈ fam.I, ∃ a > 0, ∀ᶠ N in atTop,
      a ≤ Real.exp (-S.w x i N) * ZP fam x i N := by
  constructor
  · rintro ⟨A,ha⟩ i hi x hx
    exact ⟨_,Real.exp_pos (-A),Eventually.of_forall fun N => ha i hi N x hx⟩
  intro h
  have h' : ∀ᶠ A : ℝ in atTop, ∀ i ∈ Iio k, ∀ x ∈ fam.I, ∀ N,
      Real.exp (-A) ≤ (S.FP i N x).re := by
    apply (eventually_all_finite (finite_Iio k)).mpr
    intro i hi
    refine finite_local_uniform (T := fam.I) isCompact_Icc ?_
    intro x hx
    obtain ⟨a,ha,ht⟩ := h i hi x hx
    obtain ⟨b,hb,hb'⟩ := magnetic_prefix ha ht
    have local' := flux_uniform_near size i hx (half_pos hb)
    refine ⟨_,mem_nhdsWithin_of_mem_nhds local',?_⟩
    filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually (ge_mem_nhds (half_pos hb))]
      with A hA y hy N
    have he : -(S.FP i N y - S.FP i N x).re ≤ ‖S.FP i N y - S.FP i N x‖ := by
      exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    rw [Complex.sub_re] at he
    have hx' : b ≤ (S.FP i N x).re := by
      rw [S.FP_eq i N _ hx,Complex.ofReal_re]
      exact hb' N
    change Real.exp (-A) ≤ b/2 at hA
    linarith only [hA,he,(hy N).1,hx']
  obtain ⟨A,hA⟩ := h'.exists
  refine ⟨A,fun i hi N x hx => ?_⟩
  simpa only [S.FP_eq i N _ hx,Complex.ofReal_re] using hA i hi x hx N

#print axioms XuGap.SelectedSector.finite_local_uniform
#print axioms XuGap.SelectedSector.small_boxes_iff_pointwise
end XuGap.SelectedSector
