import ChargeLimit.IntrinsicTarget

/-! Measurability by a countable cover. No measurability of
Classical.choice on a set of predicates is needed. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Intrinsic
open Ordered Physical LatticeWard Tubes Born
variable {R : QuantumTheory} {D E : Data} {L K : Regulators} {B : TestFamily}
variable {z y w u v t : ℂ} {f : Test} {n : ℕ} {α : Fin 2}
variable {S : Type} [MeasurableSpace S] {P : Measure S}

theorem cover {ι V : Type} [Countable ι] [NormedAddCommGroup V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    {F : S → V} {G : ι → Set S} {r : ι → S → V}
    (hg : ∀ i, NullMeasurableSet (G i) P) (hr : ∀ i, AEMeasurable (r i) P)
    (hc : ∀ᵐ s ∂P, ∃ i, s ∈ G i) (he : ∀ᵐ s ∂P, ∀ i, s ∈ G i → r i s = F s) :
    AEStronglyMeasurable F P := by
  classical
  have aux (v : Finset ι) : ∃ u : S → V, AEMeasurable u P ∧
      ∀ᵐ s ∂P, (∃ i ∈ v, s ∈ G i) → u s = F s := by
    induction v using Finset.induction_on with
    | empty => exact ⟨fun _ => 0,aemeasurable_const,Eventually.of_forall (by simp)⟩
    | @insert i v _ ih =>
      obtain ⟨u,hu,hs⟩ := ih
      refine ⟨_,((hr i).indicator₀ (hg i)).add (hu.indicator₀ (hg i).compl),?_⟩
      filter_upwards [he,hs] with s hh hv
      rintro ⟨j,hj,hk⟩
      by_cases hi : s ∈ G i
      · simp [hi,hh i hi]
      have hj' := (Finset.mem_insert.mp hj).resolve_left (fun h => hi (h ▸ hk))
      simp [hi,hv ⟨j,hj',hk⟩]
  choose u hu heq using aux
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun v => (hu v).aestronglyMeasurable) ?_
  filter_upwards [hc,ae_all_iff.mpr heq] with s hs hv
  obtain ⟨i,hi⟩ := hs
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with v h
  exact (hv v ⟨i,h (Finset.mem_singleton_self i),hi⟩).symm

end ChargeLimit.Intrinsic
