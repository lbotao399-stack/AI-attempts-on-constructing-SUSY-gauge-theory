import Recon.Stmt.TimeCut
import Recon.Proof.LimitWords
import Recon.Proof.Extend
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Node `LimitBox` of `Stmt/TimeCut.lean`, and cutoffs for compact sets with ordered times -/

noncomputable section
open scoped ContDiff SchwartzMap Topology Manifold
open Filter Function Metric GoT LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Xi LatticeDag.Split LatticeDag.BoundsSplit LatticeDag.FieldNodes SchwartzKernel

namespace Recon.Smooth

variable {tr : Trajectory} {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr}

theorem limitBox (hA : Leaves R z D) : LimitBox R := fun s k V K hK ho => by
  have dis : ∀ i j, i < j → Disjoint (K i) (K j) := fun i j l => Set.disjoint_left.2 fun x hx hx' => lt_irrefl _ (ho i j l x hx x hx')
  obtain ⟨A, t, hA0, h⟩ := (boundA hA V hK dis).sub s.hp s.hc
  obtain ⟨m, hm⟩ := sup_le_sn (V := E4) t
  refine ⟨m, A, fun f hf => ?_⟩
  have of : TimeOrdered f := ⟨fun j => (hK j).of_isClosed_subset (isClosed_tsupport _) (hf j), fun i j l x hx y hy => ho i j l x (hf i hx) y (hf j hy)⟩
  obtain ⟨b, h1, h2⟩ := iterLim_S s V of
  have le : semi t f ≤ ∏ j, sn m (f j) := Finset.prod_le_prod (fun j _ => apply_nonneg _ _) fun j _ => hm _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left le hA0)
  refine le_of_tendsto h2.norm ?_
  filter_upwards [h1, h] with i hb hi
  refine le_of_forall_pos_le_add fun η hη => ?_
  exact le_of_tendsto hb.norm (hi.1 f hf η hη)

/-- Compact sets with ordered times have a margin. -/
theorem exists_margin {k : ℕ} {K : Fin k → Set E4} (hK : ∀ j, IsCompact (K j)) (ho : ∀ i j, i < j → ∀ x ∈ K i, ∀ y ∈ K j, x 0 < y 0) :
    ∃ δ > 0, ∀ i j, i < j → ∀ x ∈ cthickening δ (K i), ∀ y ∈ cthickening δ (K j), x 0 < y 0 := by
  have pair (p : Fin k × Fin k) : ∃ ε : ℝ, 0 < ε ∧ (p.1 < p.2 → ∀ x ∈ K p.1, ∀ y ∈ K p.2, ε ≤ y 0 - x 0) := by
    by_cases l : p.1 < p.2
    · rcases (K p.1 ×ˢ K p.2).eq_empty_or_nonempty with e | ne
      · exact ⟨1, one_pos, fun _ x hx y hy => ((Set.eq_empty_iff_forall_not_mem.1 e) (x, y) ⟨hx, hy⟩).elim⟩
      · have c : Continuous fun q : E4 × E4 => q.2 0 - q.1 0 := by fun_prop
        obtain ⟨q, hq, hm⟩ := ((hK p.1).prod (hK p.2)).exists_isMinOn ne c.continuousOn
        exact ⟨q.2 0 - q.1 0, sub_pos.2 (ho _ _ l _ hq.1 _ hq.2), fun _ x hx y hy => hm (Set.mk_mem_prod hx hy)⟩
    · exact ⟨1, one_pos, fun l' => (l l').elim⟩
  choose ε hε h using pair
  obtain ⟨δ, hδ, hδ'⟩ := exists_small (fun p => ε p / 3) fun p => by have := hε p; positivity
  refine ⟨δ, hδ, fun i j l x hx y hy => ?_⟩
  rw [(hK _).cthickening_eq_biUnion_closedBall hδ.le] at hx hy
  obtain ⟨x', hx', hx⟩ := Set.mem_iUnion₂.1 hx
  obtain ⟨y', hy', hy⟩ := Set.mem_iUnion₂.1 hy
  have h1 := (sub_time _ _).trans (mem_closedBall_iff_norm.1 hx)
  have h2 := (sub_time _ _).trans (mem_closedBall_iff_norm.1 hy)
  have h3 := h (i, j) l x' hx' y' hy'
  have h4 := hδ' (i, j)
  have h5 := hε (i, j)
  rw [abs_le] at h1 h2; linarith [h1.2, h2.1]

/-- A cutoff around a compact set. -/
theorem exists_cutoff {K : Set E4} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) : ∃ χ : Test, tsupport χ ⊆ cthickening δ K ∧ ∀ x ∈ cthickening (δ / 2) K, χ x = 1 := by
  have hs : cthickening (δ / 2) K ⊆ interior (cthickening δ K) :=
    (cthickening_subset_thickening' hδ (half_lt_self hδ) K).trans (interior_maximal (thickening_subset_cthickening δ K) isOpen_thickening)
  obtain ⟨f, h1, h2, -⟩ := exists_smooth_one_nhds_of_subset_interior 𝓘(ℝ, E4) isClosed_cthickening hs
  have sup : tsupport (fun x => (f x : ℂ)) ⊆ cthickening δ K := by
    refine closure_minimal (fun x hx => ?_) isClosed_cthickening
    by_contra n
    exact hx (by simp [h2 x n])
  have hc : HasCompactSupport fun x => (f x : ℂ) := hK.cthickening.of_isClosed_subset (isClosed_tsupport _) sup
  have sm : ContDiff ℝ ∞ fun x => (f x : ℂ) := Complex.ofRealCLM.contDiff.comp f.contMDiff.contDiff
  refine ⟨hc.toSchwartzMap sm, sup, fun x hx => ?_⟩
  change (f x : ℂ) = 1
  rw [h1.self_of_nhdsSet x hx, Complex.ofReal_one]

/-- `Extend` for any cutoffs. -/
theorem extend_of {k : ℕ} (T : (Fin k → Test) → ℂ) (L : Fin k → Set E4) (C : ℝ) (m : ℕ) (χ : Fin k → Test) (c2 : ∀ j, tsupport (χ j) ⊆ L j)
    (hb : ∀ f : Fin k → Test, (∀ j, tsupport (f j) ⊆ L j) → ‖T f‖ ≤ C * ∏ j, sn m (f j))
    (hadd : ∀ (f : Fin k → Test) (a : Fin k) (x x' : Test), (∀ j, tsupport (update f a x j) ⊆ L j) → (∀ j, tsupport (update f a x' j) ⊆ L j) →
      T (update f a (x + x')) = T (update f a x) + T (update f a x'))
    (hsmul : ∀ (f : Fin k → Test) (a : Fin k) (c : ℂ) (x : Test), (∀ j, tsupport (update f a x j) ⊆ L j) → T (update f a (c • x)) = c * T (update f a x)) :
    ∃ (W : Multil k) (m' : ℕ), BddBy W m' ∧ ∀ f : Fin k → Test, (∀ j x, f j x ≠ 0 → χ j x = 1) → W f = T f := by
  choose l A n hA hL hn using fun j => exists_mul_bound (χ j) m
  have supp : ∀ (f : Fin k → Test) j, tsupport (l j (f j)) ⊆ L j := fun f j => by
    refine (closure_mono fun x hx => ?_).trans (c2 j)
    rw [mem_support, hL] at hx
    exact right_ne_zero_of_mul hx
  have up : ∀ (f : Fin k → Test) a x, (fun j => l j (update f a x j)) = update (fun j => l j (f j)) a (l a x) := fun f a x => by
    funext j
    by_cases e : j = a
    · subst e; simp
    · simp [update_of_ne e]
  let W : Multil k :=
    { toFun := fun f => T fun j => l j (f j)
      map_update_add' := by
        intro d f a x x'
        obtain rfl := Subsingleton.elim d (instDecidableEqFin k)
        have h := supp (update f a x); have h' := supp (update f a x')
        have e := up f a x; have e' := up f a x'
        rw [up, up, up, map_add]
        exact hadd _ a _ _ (fun j => by rw [← congrFun e j]; exact h j) (fun j => by rw [← congrFun e' j]; exact h' j)
      map_update_smul' := by
        intro d f a c x
        obtain rfl := Subsingleton.elim d (instDecidableEqFin k)
        have h := supp (update f a x)
        have e := up f a x
        rw [up, up, map_smul]
        exact hsmul _ a c _ (fun j => by rw [← congrFun e j]; exact h j) }
  refine ⟨W, Finset.univ.sup n, ⟨|C| * ∏ j, A j, fun f => ?_⟩, fun f hf => ?_⟩
  · refine (hb _ (supp f)).trans ?_
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    refine mul_le_mul (le_abs_self C) (Finset.prod_le_prod (fun _ _ => sn_nonneg _ _) fun j _ => (hn j (f j)).trans ?_)
      (Finset.prod_nonneg fun _ _ => sn_nonneg _ _) (abs_nonneg C)
    exact mul_le_mul_of_nonneg_left (sn_mono (Finset.le_sup (Finset.mem_univ j)) _) (hA j)
  · change T (fun j => l j (f j)) = T f
    congr 1; funext j; ext x
    rw [hL]
    by_cases hx : f j x = 0
    · simp [hx]
    · rw [hf j x hx, mul_one]

end Recon.Smooth
