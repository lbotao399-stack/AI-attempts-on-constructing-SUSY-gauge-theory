import MassLift.Mixed

/-! Uniform translation between scalar prescriptions. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit LatticeDag.Compact
open XuGap.ActualFiniteSU2OverlapU01
variable {tr : Trajectory}
def MarginalBound (G : Set Label) (e : Scalar) : Prop :=
  ∀ (𝓥 : Finset Label) (ρ : ℝ), (∀ V ∈ 𝓥, V ∈ G) →
    ∃ K : ℝ, 0 ≤ K ∧ ∃ r : ℕ, ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      ∀ V ∈ 𝓥, ∀ f : Test, tsupport f ⊆ Metric.closedBall 0 ρ →
        (∀ j ≤ r, SchwartzMap.seminorm ℂ 0 j f ≤ 1) → ‖e i N V f‖ ≤ K

/-- A change on both sides, with a common bounded increment.
The old and new prescriptions themselves may be unbounded. -/
theorem change_both {R : Renormalization tr} {D : Notes tr} {z z' e w' : Scalar}
    (he : MarginalBound D.G e)
    (ha : ∀ i N, vac tr i N ≠ 0 → ∀ V f, z' i N V f = z i N V f + e i N V f)
    (hb : ∀ i N, vac (massless tr) i N ≠ 0 → ∀ V f,
      w' i N V f = D.z i N V f + e i N V f)
    (h : MassComparison R z D) :
    MassComparison R z' { D with z := w' } := by
  intro 𝓥 k ρ ε hG hε
  obtain ⟨K, hK, s, hs⟩ := he 𝓥 ρ hG
  obtain ⟨r, hr⟩ := h 𝓥 k ρ ε hG hε
  refine ⟨max r s, ?_⟩
  filter_upwards [hs, hr] with i hs hr η hη
  have hk : 0 < (1 + K) ^ k := pow_pos (by linarith) _
  filter_upwards [hs, hr _ (div_pos hη hk)] with N hs hr t ht
  let c : Mark → ℂ := fun p => e i N p.1 p.2
  change ‖wordVal R z' i N t - wordVal D.R w' i N t‖ ≤ η
  rw [← finish R z z' i N c t (fun hv p => ha i N hv p.1 p.2),
      ← finish D.R D.z w' i N c t (fun hv p => hb i N hv p.1 p.2)]
  apply (translate R z i N c).gap (translate D.R D.z i N c) hK hη ht.len
  · intro u hu
    rw [start, start]
    exact hr u ((ht.sublist hu).mono (le_max_left _ _) (Set.Subset.refl _))
  · intro p hp
    exact hs p.1 (ht.label p hp) p.2 (ht.supp p hp)
      (fun j hj => ht.norm p hp j (hj.trans (le_max_right _ _)))

theorem MarginalBound.neg {G : Set Label} {e : Scalar} (h : MarginalBound G e) :
    MarginalBound G (-e) := by
  intro 𝓥 ρ hG
  obtain ⟨K, hK, r, hr⟩ := h 𝓥 ρ hG
  refine ⟨K, hK, r, ?_⟩
  filter_upwards [hr] with i hi
  filter_upwards [hi] with N hN V hV f hf hj
  simpa only [Pi.neg_apply, norm_neg] using hN V hV f hf hj

def marginal (D : Notes tr) : Scalar := fun i N V f => wordVal D.R D.z i N [(V, f)]

/-- The one-letter input over a finite alphabet. All maxima are taken
before the period and the cutoff are chosen. -/
theorem bounded {D : Notes tr} (h : ScalarCentred D) : MarginalBound D.G (marginal D) := by
  classical
  intro 𝓥 ρ hG
  have aux : ∀ V : 𝓥, ∃ (C : ℝ) (r : ℕ), ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      ∀ f : Test, tsupport f ⊆ Metric.closedBall 0 ρ →
        (∀ j ≤ r, SchwartzMap.seminorm ℂ 0 j f ≤ 1) →
          ‖marginal D i N V.val f‖ ≤ C := fun V => h _ (hG _ V.property) ρ
  choose C r hr using aux
  obtain ⟨B, hB⟩ := (Finset.univ.image C).exists_le
  obtain ⟨s, hs⟩ := (Finset.univ.image r).exists_le
  refine ⟨max B 0, le_max_right _ _, s, ?_⟩
  filter_upwards [eventually_all.2 hr] with i hi
  filter_upwards [eventually_all.2 hi] with N hN V hV f hf hj
  let p : 𝓥 := ⟨V, hV⟩
  have rp := hs (r p) (Finset.mem_image_of_mem _ (Finset.mem_univ p))
  exact (hN p f hf fun j hj' => hj j (hj'.trans rp)).trans
    ((hB (C p) (Finset.mem_image_of_mem _ (Finset.mem_univ p))).trans (le_max_left _ _))

#print axioms MassLift.MarginalBound
#print axioms MassLift.change_both
#print axioms MassLift.MarginalBound.neg
#print axioms MassLift.marginal
#print axioms MassLift.bounded

end MassLift
end
