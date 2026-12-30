import SectorGap.PeriodBoxes

/-!
# The original P bound is exactly fixed-word boundedness

The last scaling with the zero-order seminorm follows
LatticeDag.Split.Fields.PLimits (Claude, Hope7Happiness).
-/

noncomputable section
namespace SectorGap.PeriodBaire
open Filter Topology Function GoT LatticeGap LatticeGap.Xi LatticeDag
open LatticeDag.Split LatticeDag.Xi LatticeDag.Compact LatticeDag.BoundsSplit

variable {P : Programme}

theorem bound {X : Auxiliary P} (h : Fixed X) : PeriodicBound X := by
  classical
  intro k V K hK hS
  obtain ⟨A, t, hA, h⟩ := boxes h V hK hS
  refine ⟨A + 1, insert (0, 0) t, h.mono fun i hi f hf => ?_⟩
  have m : semi t f ≤ semi (insert (0, 0) t) f := semi_mono (Finset.subset_insert _ _) f
  by_cases z : ∃ j, f j = 0
  · obtain ⟨j, hj⟩ := z
    refine Eventually.of_forall fun N => ?_
    have h0 := (multiP X).smulR i N k V f j 0 0
    rw [zero_mul, zero_smul, ← hj, update_eq_self] at h0
    rw [show X.corr i N (List.ofFn fun j => (V j, f j)) = 0 from h0, norm_zero]
    exact mul_nonneg (by linarith) (semi_nonneg _ _)
  · have pos : 0 < semi (insert (0, 0) t) f := Finset.prod_pos fun j _ => by
      push_neg at z
      obtain ⟨x, hx⟩ : ∃ x, f j x ≠ 0 := by
        by_contra n; push_neg at n; exact z j (SchwartzMap.ext n)
      have h1 := (SchwartzMap.norm_le_seminorm ℂ (f j) x)
      have h2 : SchwartzMap.seminorm ℂ 0 0 (f j) ≤ (insert (0, 0) t).sup (schwartzSeminormFamily ℂ E4 ℂ) (f j) :=
        Finset.le_sup (f := schwartzSeminormFamily ℂ E4 ℂ) (Finset.mem_insert_self (0, 0) t) (f j)
      exact (norm_pos_iff.2 hx).trans_le (h1.trans h2)
    filter_upwards [hi.1 f hf _ pos] with N hN
    refine hN.trans ?_
    have := mul_le_mul_of_nonneg_left m hA
    simp only [semi] at this ⊢
    linarith

theorem fixed_of_bound {X : Auxiliary P} (h : PeriodicBound X) : Fixed X := by
  intro l hl
  let f : Fin l.length → Test := fun j => (l.get j).2
  let V : Fin l.length → Label := fun j => (l.get j).1
  have ht : tests l = List.ofFn f := by
    conv_lhs => rw [tests, ← List.ofFn_get l, List.map_ofFn]
    rfl
  rw [ht, sepP_ofFn] at hl
  obtain ⟨C, s, hc⟩ := h l.length V (fun j => tsupport (f j)) (fun j => (hl.1 j).isCompact)
    fun g hg => (sepP_ofFn g).mpr ⟨fun j => (hl.1 j).isCompact.of_isClosed_subset
      (isClosed_tsupport _) (hg j), fun j => (hg j).trans (hl.2.1 j),
      fun i j hij => (Set.prod_mono (hg i) (hg j)).trans (hl.2.2 i j hij)⟩
  refine ⟨C * semi s f, ?_⟩
  filter_upwards [hc] with i hi
  have t := hi f (fun _ => Set.Subset.rfl)
  rwa [show (List.ofFn fun j => (V j, f j)) = l from List.ofFn_get l] at t

theorem fixed_iff (X : Auxiliary P) : Fixed X ↔ PeriodicBound X :=
  ⟨bound, fixed_of_bound⟩

theorem fixed_of_estimate {X : Auxiliary P} (h : PeriodicEstimate X) : Fixed X :=
  fixed_of_bound (periodicBound h)

#print axioms SectorGap.PeriodBaire.bound
#print axioms SectorGap.PeriodBaire.fixed_of_bound
#print axioms SectorGap.PeriodBaire.fixed_iff
#print axioms SectorGap.PeriodBaire.fixed_of_estimate
end SectorGap.PeriodBaire
