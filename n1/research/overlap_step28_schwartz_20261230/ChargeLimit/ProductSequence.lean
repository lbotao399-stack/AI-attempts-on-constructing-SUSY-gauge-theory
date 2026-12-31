import ChargeLimit.LatticeSlots

/-! Test the full signed sequence, either for boundedness or for
convergence, on separated compact products only. This is a statement
before any extraction, graph bound or Hilbert-space representation. -/
noncomputable section
open Paper MeasureTheory Filter Set SchwartzKernel
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
variable {k : ℕ}

lemma generate_cover {ι : Type*} (s : Finset ι) (U : ι → Set (Points k))
    (g : ι → Fin k → Test) (hu : ∀ i, ∀ x ∈ U i, packet (g i) x = 1)
    (S : 𝓢(Points k,ℂ) → Prop) (hz : S 0) (ha : ∀ f q, S f → S q → S (f+q))
    (hg : ∀ i ψ, S (multiply (packetTest (g i)) ψ))
    (φ : 𝓢(Points k,ℂ)) (hc : ∀ x, φ x ≠ 0 → ∃ i ∈ s, x ∈ U i) : S φ := by
  classical
  induction s using Finset.induction_on generalizing φ with
  | empty =>
    have he : φ = 0 := by
      ext x
      exact Classical.byContradiction fun hx => by simpa using hc x hx
    rwa [he]
  | @insert i s hi ih =>
    let ψ := multiply (packetTest (g i)) φ
    have he : S (φ-ψ) := by
      apply ih
      intro x hx
      change φ x - multiply (packetTest (g i)) φ x ≠ 0 at hx
      rw [multiply_apply] at hx
      have hφ : φ x ≠ 0 := fun h => hx (by rw [h,mul_zero,sub_self])
      obtain ⟨j,hj,hx'⟩ := hc x hφ
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact (hx (by rw [show packetTest (g j) x = 1 from hu j x hx',one_mul,sub_self])).elim
      exact ⟨j,hj,hx'⟩
    simpa only [sub_add_cancel] using ha _ ψ he (hg i φ)

theorem generate_ordered (S : 𝓢(Points k,ℂ) → Prop) (hz : S 0)
    (ha : ∀ f q, S f → S q → S (f+q))
    (hg : ∀ g, Mask g → ∀ ψ, S (multiply (packetTest g) ψ))
    (φ : 𝓢(Points k,ℂ)) (ho : TimeOrdered φ) : S φ := by
  let J := ↥(tsupport φ)
  choose g U hm hu hx h1 using fun x : J => mask_exists (ho.2 x.property)
  obtain ⟨s,hs⟩ := ho.1.isCompact.elim_finite_subcover U hu
    (fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,hx ⟨x,h⟩⟩)
  refine generate_cover s U g h1 S hz ha (fun i => hg _ (hm i)) φ ?_
  intro x hw
  obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (hs (subset_tsupport _ hw))
  exact ⟨i,hi,hx'⟩

variable {L : Regulators}

def ProductsBounded (L : Regulators) : Prop :=
  ∀ {k} (l : Fin k → Paper.Field) (f : Fin k → Test), Mask f →
    ∃ C : ℝ, ∀ n, ‖L.correlation l (packetTest f) n‖ ≤ C

def ProductsCauchy (L : Regulators) : Prop :=
  ∀ {k} (l : Fin k → Paper.Field) (f : Fin k → Test), Mask f →
    CauchySeq (L.correlation l (packetTest f))

theorem products_bounded : ProductsBounded L ↔ L.Bounded := by
  refine ⟨fun h k l φ ho => ?_,fun h _ l f hf => h l _ hf.ordered⟩
  refine generate_ordered (fun p => ∃ C : ℝ, ∀ n, ‖L.functional l n p‖ ≤ C)
    ⟨0,fun n => by rw [map_zero,norm_zero]⟩ ?_ ?_ φ ho
  · rintro f q ⟨C,hC⟩ ⟨D,hD⟩
    refine ⟨C+D,fun n => ?_⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hC n) (hD n))
  intro g hg ψ
  refine packet_bounded (localized L l g) (localized_slotted L l g) ?_ ψ
  intro f
  simp_rw [localized_packet]
  exact h _ _ (hg.mul f)

theorem products_converge : L.Scaling ∧ ProductsCauchy L ↔ L.Converges := by
  refine ⟨?_,fun h => ⟨h.scaling,fun l f hf => h.cauchy l _ hf.ordered⟩⟩
  rintro ⟨hs,h⟩
  refine ⟨hs.cutoff,hs.positive,hs.spacing,hs.period,hs.coupling,hs.parity,?_⟩
  intro k l φ ho
  refine generate_ordered (fun p => CauchySeq fun n => L.functional l n p)
    ?_ ?_ ?_ φ ho
  · simp only [map_zero]
    exact cauchySeq_const _
  · intro f q hf hq
    simp only [map_add]
    exact hf.add hq
  intro g hg ψ
  refine packet_cauchy (localized L l g) (localized_slotted L l g) ?_ ψ
  intro f
  simp_rw [localized_packet]
  exact h _ _ (hg.mul f)

theorem ProductsBounded.extract (h : ProductsBounded L) (hs : L.Scaling) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (L.along φ).Converges :=
  Regulators.Bounded.extract (products_bounded.mp h) hs

end ChargeLimit.Heat
