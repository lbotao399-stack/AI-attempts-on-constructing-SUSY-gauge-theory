import VacuumBounds

/-! # Simultaneous exclusion by one measure-preserving move per event -/
namespace Paper.Occupied
open MeasureTheory
noncomputable section
variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α}

omit [MeasurableSpace α] in
private theorem hidden_indicator_nonneg {F : α → ℝ} (hf : ∀ u, 0 ≤ F u)
    (S : Set α) (u : α) : 0 ≤ S.indicator F u := by
  by_cases hu : u ∈ S
  · rw [Set.indicator_of_mem hu]
    exact hf u
  · rw [Set.indicator_of_notMem hu]

private theorem hidden_packing_step {S G : Set α} (hs : MeasurableSet S)
    (hg : MeasurableSet G) {F : α → ℝ} (hf : Integrable F μ) (hn : ∀ u, 0 ≤ F u)
    {T : α → α} (ht : MeasurePreserving T μ μ)
    (hkeep : ∀ u ∈ S, T u ∈ S) (hout : ∀ u ∈ G, T u ∉ G)
    {κ : ℝ} (hmove : ∀ u ∈ G, κ * F u ≤ F (T u)) :
    (1+κ) * (∫ u in S ∩ G, F u ∂μ) ≤ ∫ u in S, F u ∂μ := by
  have hb := hs.diff hg
  have hi := hf.indicator hb
  have ha : AEStronglyMeasurable ((S \ G).indicator F) (Measure.map T μ) := by
    rw [ht.map_eq]
    exact hi.aestronglyMeasurable
  have hcost : κ * (∫ u in S ∩ G, F u ∂μ) ≤ ∫ u in S \ G, F u ∂μ := by
    calc
      _ = ∫ u, κ * (S ∩ G).indicator F u ∂μ := by
        rw [integral_const_mul,integral_indicator (hs.inter hg)]
      _ ≤ ∫ u, (S \ G).indicator F (T u) ∂μ := by
        refine integral_mono ((hf.indicator (hs.inter hg)).const_mul κ)
          (ht.integrable_comp_of_integrable hi) ?_
        intro u
        by_cases hu : u ∈ S ∩ G
        · have hu' : T u ∈ S \ G := ⟨hkeep u hu.1,hout u hu.2⟩
          change κ * (S ∩ G).indicator F u ≤ (S \ G).indicator F (T u)
          rw [Set.indicator_of_mem hu,Set.indicator_of_mem hu']
          exact hmove u hu.2
        · dsimp only
          rw [Set.indicator_of_notMem hu,mul_zero]
          exact hidden_indicator_nonneg hn _ _
      _ = _ := by
        rw [← integral_map ht.measurable.aemeasurable ha,ht.map_eq,integral_indicator hb]
  rw [add_mul,one_mul]
  exact (add_le_add le_rfl hcost).trans_eq (integral_inter_add_sdiff hg hf.integrableOn)

/-- Only forward preservation of the other good events is needed.
The moves need not commute or be injective. -/
theorem hidden_packing [Fintype ι] (G : ι → Set α) (hg : ∀ i, MeasurableSet (G i))
    (F : α → ℝ) (hf : Integrable F μ) (hn : ∀ u, 0 ≤ F u)
    (T : ι → α → α) (ht : ∀ i, MeasurePreserving (T i) μ μ)
    (hkeep : ∀ i j, j ≠ i → ∀ u ∈ G j, T i u ∈ G j)
    (hout : ∀ i, ∀ u ∈ G i, T i u ∉ G i)
    {κ : ℝ} (hk : 0 ≤ κ) (hmove : ∀ i, ∀ u ∈ G i, κ * F u ≤ F (T i u))
    (C : Set α) (hc : MeasurableSet C) (hsub : C ⊆ ⋂ i, G i) :
    (1+κ)^Fintype.card ι * (∫ u in C, F u ∂μ) ≤ ∫ u, F u ∂μ := by
  classical
  let A := fun s : Finset ι => {u : α | ∀ i ∈ s, u ∈ G i}
  have hempty : A ∅ = Set.univ := by ext u; simp [A]
  have hins (i : ι) (s : Finset ι) : A (insert i s) = A s ∩ G i := by
    ext u
    simp [A,and_comm]
  have hall (s : Finset ι) :
      MeasurableSet (A s) ∧ (1+κ)^s.card * (∫ u in A s, F u ∂μ) ≤ ∫ u, F u ∂μ := by
    induction s using Finset.induction_on with
    | empty => simp [hempty]
    | @insert i s hi ih =>
      have hfix (u : α) (hu : u ∈ A s) : T i u ∈ A s := by
        intro j hj
        exact hkeep i j (fun he => hi (he ▸ hj)) u (hu j hj)
      rw [hins,Finset.card_insert_of_notMem hi,pow_succ,mul_assoc]
      have hstep := hidden_packing_step ih.1 (hg i) hf hn (ht i) hfix (hout i) (hmove i)
      exact ⟨ih.1.inter (hg i),(mul_le_mul_of_nonneg_left hstep (by positivity)).trans ih.2⟩
  obtain ⟨hA,hbound⟩ := hall Finset.univ
  have hs : C ⊆ A Finset.univ := fun _ hu i _ => Set.mem_iInter.mp (hsub hu) i
  have hle : (∫ u in C, F u ∂μ) ≤ ∫ u in A Finset.univ, F u ∂μ := by
    rw [← integral_indicator hc,← integral_indicator hA]
    refine integral_mono (hf.indicator hc) (hf.indicator hA) ?_
    intro u
    by_cases hu : u ∈ C
    · rw [Set.indicator_of_mem hu,Set.indicator_of_mem (hs hu)]
    · rw [Set.indicator_of_notMem hu]
      exact hidden_indicator_nonneg hn _ _
  rw [Finset.card_univ] at hbound
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans hbound

end
end Paper.Occupied
