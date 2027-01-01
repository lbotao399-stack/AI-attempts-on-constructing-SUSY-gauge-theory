import TargetReconstruction.OneLattice.Nodes

namespace TargetReconstruction.OneLattice
open Paper Metric
open scoped ContDiff Manifold
noncomputable section

/-- A finite smooth partition on a compact set, with supports in small balls. -/
private theorem ballPartition {Q : Set Space} (hQ : IsCompact Q) {r : ℝ} (hr : 0 < r) :
    ∃ (S : Finset Space) (φ : S → Test), (∀ i, HasCompactSupport (φ i)) ∧
      (∀ i, tsupport (φ i) ⊆ ball i.val r) ∧ ∀ x ∈ Q, ∑ i, φ i x = 1 := by
  obtain ⟨S, hS⟩ := hQ.elim_finite_subcover (fun c => ball c r) (fun _ => isOpen_ball)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, mem_ball_self hr⟩)
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Space) hQ.isClosed
    (fun i : S => ball i.val r) (fun _ => isOpen_ball) (by simpa only [Set.iUnion_subtype] using hS)
  let g (i : S) (x : Space) : ℂ := f i x
  have hs (i : S) : tsupport (g i) ⊆ ball i.val r :=
    (tsupport_comp_subset Complex.ofReal_zero (f i)).trans (hf i)
  have hc (i : S) : HasCompactSupport (g i) :=
    (isCompact_closedBall i.val r).of_isClosed_subset (isClosed_tsupport _) ((hs i).trans ball_subset_closedBall)
  have hd (i : S) : ContDiff ℝ ∞ (g i) :=
    Complex.ofRealCLM.contDiff.comp (contMDiff_iff_contDiff.mp (f i).contMDiff)
  refine ⟨S, fun i => (hc i).toSchwartzMap (hd i), hc, hs, fun x hx => ?_⟩
  change ∑ i, (↑(f i x) : ℂ) = 1
  rw [← Complex.ofReal_sum, ← finsum_eq_sum_of_fintype, f.sum_eq_one hx, Complex.ofReal_one]

/-- Products meeting the compact set have strictly decreasing support times. -/
theorem partitionNode : PartitionNode := by
  classical
  intro k K hK hsub
  have ho : IsOpen (ordered k) := by
    have hc (j : Fin k) : Continuous fun y : Fin k → Space => y j 3 := by fun_prop
    simp only [ordered, Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_lt (hc j) (hc i)
  obtain ⟨δ, hδ, hnear⟩ := hK.exists_cthickening_subset_open ho hsub
  let Q := ⋃ j : Fin k, (fun x : Fin k → Space => x j) '' K
  have hQ : IsCompact Q := isCompact_iUnion fun j => hK.image (continuous_apply j)
  obtain ⟨S, φ, hc, hs, hsum⟩ := ballPartition hQ (half_pos hδ)
  let good (u : Fin k → S) := ∃ w ∈ K, ∀ j, w j ∈ tsupport (φ (u j))
  let J := Finset.univ.filter good
  let e := J.equivFin.symm
  refine ⟨J.card, fun i j => φ ((e i).val j), fun _ _ => hc _, ?_, ?_⟩
  · intro i a b hab x hx y hy
    obtain ⟨w, hw, hu⟩ := (Finset.mem_filter.mp (e i).property).2
    have close (j : Fin k) (v : Space) (hv : v ∈ tsupport (φ ((e i).val j))) : dist v (w j) ≤ δ :=
      (dist_triangle_right v (w j) ((e i).val j).val).trans
        ((add_le_add (mem_ball.mp (hs _ hv)).le (mem_ball.mp (hs _ (hu j))).le).trans_eq (add_halves δ))
    let z (j : Fin k) := if j = a then x else if j = b then y else w j
    have hz : dist z w ≤ δ := by
      refine (dist_pi_le_iff hδ.le).mpr fun j => ?_
      unfold z
      split
      · subst j; exact close a x hx
      split
      · subst j; exact close b y hy
      simpa using hδ.le
    have hz' := hnear (mem_cthickening_of_dist_le z w δ K hw hz)
    simpa [z, hab.ne'] using hz' a b hab
  · intro x hx
    let p (u : Fin k → S) := ∏ j, φ (u j) (x j)
    calc
      _ = ∑ u ∈ J, p u := (e.sum_comp (fun u => p u.val)).trans (Finset.sum_attach J p)
      _ = ∑ u, p u := Finset.sum_filter_of_ne fun u _ h =>
        ⟨x, hx, fun j => subset_tsupport _ (fun he => h (Finset.prod_eq_zero (Finset.mem_univ j) he))⟩
      _ = ∏ j, ∑ i, φ i (x j) := (Fintype.prod_sum (fun j (i : S) => φ i (x j))).symm
      _ = 1 := Finset.prod_eq_one fun j _ => hsum _ (Set.mem_iUnion.mpr ⟨j, x, hx, rfl⟩)

end
end TargetReconstruction.OneLattice
