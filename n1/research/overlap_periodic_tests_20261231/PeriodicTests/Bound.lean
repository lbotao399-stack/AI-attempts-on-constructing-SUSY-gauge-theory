import PeriodicTests.Readings

/-! The single-word hypothesis is equivalent to the former DAG bound for periodic readings. -/

noncomputable section
open Filter Topology Function GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Split LatticeDag.ChargeWitness
namespace PeriodicTests

open LatticeDag.Xi LatticeDag.Compact LatticeDag.BoundsSplit

variable {P : Programme}

/-- In the last step of PLimits.periodicBound only the bound on limiting values is used. -/
theorem periodic_bound {X : Auxiliary P} (h : Pointwise X) : PeriodicBound X := by
  classical
  intro k V K hK hS
  obtain ⟨A, t, hA, h⟩ := on_box h V hK hS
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
        exact not_forall.mp fun hall => z j (SchwartzMap.ext hall)
      have h1 := (SchwartzMap.norm_le_seminorm ℂ (f j) x)
      have h2 : SchwartzMap.seminorm ℂ 0 0 (f j) ≤ (insert (0, 0) t).sup (schwartzSeminormFamily ℂ E4 ℂ) (f j) :=
        Finset.le_sup (f := schwartzSeminormFamily ℂ E4 ℂ) (Finset.mem_insert_self (0, 0) t) (f j)
      exact (norm_pos_iff.2 hx).trans_le (h1.trans h2)
    filter_upwards [hi.1 f hf _ pos] with N hN
    refine hN.trans ?_
    have := mul_le_mul_of_nonneg_left m hA
    simp only [famP, semi] at this hN ⊢
    linarith

theorem pointwise_of_bound {X : Auxiliary P} (h : PeriodicBound X) : Pointwise X := by
  intro l hl
  let f : Fin l.length → Test := fun j => (l.get j).2
  let V : Fin l.length → Label := fun j => (l.get j).1
  have ht : tests l = List.ofFn f := by
    conv_lhs => rw [tests, ← List.ofFn_get l, List.map_ofFn]
    rfl
  rw [ht, sepP_ofFn] at hl
  let K := fun j => tsupport (f j)
  have hc : ∀ j, IsCompact (K j) := fun j => (hl.1 j).isCompact
  obtain ⟨C, t, hb⟩ := h l.length V K hc fun g hg => (sepP_ofFn g).mpr
    ⟨fun j => (hc j).of_isClosed_subset (isClosed_tsupport _) (hg j), fun j => (hg j).trans (hl.2.1 j),
      fun i j ij => (Set.prod_mono (hg i) (hg j)).trans (hl.2.2 i j ij)⟩
  refine ⟨C * semi t f, hb.mono fun i hi => ?_⟩
  have hword : (List.ofFn fun j => (V j, f j)) = l := List.ofFn_get l
  have b := hi f fun _ => Set.Subset.rfl
  rwa [hword] at b

theorem pointwise_iff {X : Auxiliary P} : Pointwise X ↔ PeriodicBound X :=
  ⟨periodic_bound, pointwise_of_bound⟩

theorem pointwise_of_estimate {X : Auxiliary P} (h : PeriodicEstimate X) : Pointwise X :=
  pointwise_of_bound (Split.periodicBound h)

end PeriodicTests

#print axioms PeriodicTests.periodic_bound
#print axioms PeriodicTests.pointwise_of_bound
#print axioms PeriodicTests.pointwise_iff
#print axioms PeriodicTests.pointwise_of_estimate
