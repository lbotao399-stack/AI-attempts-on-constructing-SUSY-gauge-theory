import TargetUniformOrder.Approx

/-! Finite internal nets for tests under a stronger finite family of seminorms. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable [FiniteDimensional ℝ X]

theorem finite_net {K : Set X} (hK : IsCompact K) {s : Orders}
    (T : Set (TestSpace X)) (hs : T ⊆ testsOn K)
    (hT : ∀ f ∈ T, gauge (extra s) f ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : Set (TestSpace X), t.Finite ∧ t ⊆ T ∧
      ∀ f ∈ T, ∃ g ∈ t, gauge s (f - g) ≤ ε := by
  letI := isCompact_iff_compactSpace.mp hK
  obtain ⟨R',hR'⟩ := hK.isBounded.exists_norm_le
  let R := max R' 1
  have h₁ : 1 ≤ R := le_max_right _ _
  have hR : ∀ x ∈ K, ‖x‖ ≤ R := fun x hx => (hR' x hx).trans (le_max_left _ _)
  let D := R^(s.sup Prod.fst)
  have hD : 0 < D := pow_pos (zero_lt_one.trans_le h₁) _
  have hδ := div_pos hε hD
  obtain ⟨a,ha,fin,cover⟩ := Metric.finite_approx_of_totallyBounded
    (bounded_bank (K := K) T hT) (ε / D) hδ
  have aprop (x : a) : ∃ g ∈ T, bank K s g = x.val := ha x.property
  choose e he he' using aprop
  letI := fin.fintype
  refine ⟨range e,finite_range e,range_subset_iff.mpr he,fun f hf => ?_⟩
  obtain ⟨x,hx,hd⟩ := mem_iUnion₂.mp (cover (mem_image_of_mem _ hf))
  refine ⟨e ⟨x,hx⟩,mem_range_self _,?_⟩
  have hid := he' ⟨x,hx⟩
  change dist (bank K s f) x < ε / D at hd
  change bank K s (e ⟨x,hx⟩) = x at hid
  rw [← hid] at hd
  exact (distance_bound hK.isClosed h₁ hR (hs hf) (hs (he _)) hδ.le hd.le).trans
    (mul_div_cancel₀ ε hD.ne').le

end
end TargetReconstruction.UniformOrder
