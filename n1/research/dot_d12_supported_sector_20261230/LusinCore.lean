import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Bases
import Mathlib.Analysis.SpecificLimits.Basic

open Set MeasureTheory Measure TopologicalSpace
open scoped ENNReal
namespace DotD12Lusin

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y]

/-- Lusin's compact-continuity construction with an explicitly supplied
summable loss budget and enumerated topological basis. For each basic
preimage partition, approximate both pieces by closed compacts, and then
intersect all retained unions. -/
theorem lusin_core (μ : Measure X) [IsFiniteMeasure μ] [InnerRegularCompactLTTop μ]
    (K : Set X) (f : X → Y) (B : ℕ → Set Y)
    (ε : ℕ → ℝ≥0∞) (a : ℝ≥0∞)
    (hK : IsCompact K) (hf : Measurable f)
    (hB : IsTopologicalBasis (range B))
    (hε : ∀ n, ε n ≠ 0)
    (hbudget : a + ∑' n, (ε n + ε n) < μ K) :
    ∃ S : Set X, IsCompact S ∧ S ⊆ K ∧ a < μ S ∧ ContinuousOn f S := by
  have hBopen : ∀ n, IsOpen (B n) := fun n => hB.isOpen (mem_range_self n)
  let P := fun n => K ∩ f ⁻¹' B n
  let Q := fun n => K \ f ⁻¹' B n
  have hP : ∀ n, MeasurableSet (P n) :=
    fun n => hK.isClosed.measurableSet.inter (hf (hBopen n).measurableSet)
  have hQ : ∀ n, MeasurableSet (Q n) :=
    fun n => hK.isClosed.measurableSet.diff (hf (hBopen n).measurableSet)
  choose C hCP hCc hCμ using fun n =>
    (hP n).exists_isCompact_sdiff_lt (measure_ne_top μ _) (hε n)
  choose D hDQ hDc hDμ using fun n =>
    (hQ n).exists_isCompact_sdiff_lt (measure_ne_top μ _) (hε n)
  let A := fun n => C n ∪ D n
  have hAc : ∀ n, IsClosed (A n) := fun n => (hCc n).isClosed.union (hDc n).isClosed
  have hloss : ∀ n, μ (K \ A n) ≤ ε n + ε n := by
    intro n
    have hsub : K \ A n ⊆ (P n \ C n) ∪ (Q n \ D n) := by
      intro x hx
      by_cases h : f x ∈ B n
      · exact Or.inl ⟨⟨hx.1, h⟩, fun hh => hx.2 (Or.inl hh)⟩
      · exact Or.inr ⟨⟨hx.1, h⟩, fun hh => hx.2 (Or.inr hh)⟩
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add (hCμ n).le (hDμ n).le))
  let S := K ∩ ⋂ n, A n
  have hSK : S ⊆ K := inter_subset_left
  have hSA : ∀ n, S ⊆ A n := fun n => inter_subset_right.trans (iInter_subset A n)
  have hS : IsCompact S := hK.of_isClosed_subset
    (hK.isClosed.inter (isClosed_iInter hAc)) hSK
  have hcover : K ⊆ S ∪ ⋃ n, K \ A n := by
    intro x hx
    by_cases hs : x ∈ S
    · exact Or.inl hs
    · right
      have hnot : ¬ ∀ n, x ∈ A n := by
        intro h
        exact hs ⟨hx, mem_iInter.2 h⟩
      push Not at hnot
      obtain ⟨n, hn⟩ := hnot
      exact mem_iUnion.2 ⟨n, hx, hn⟩
  have hμ : μ K ≤ μ S + ∑' n, (ε n + ε n) := calc
    μ K ≤ μ (S ∪ ⋃ n, K \ A n) := measure_mono hcover
    _ ≤ μ S + μ (⋃ n, K \ A n) := measure_union_le _ _
    _ ≤ μ S + ∑' n, μ (K \ A n) :=
      add_le_add (le_refl _) (measure_iUnion_le _)
    _ ≤ μ S + ∑' n, (ε n + ε n) :=
      add_le_add (le_refl _) (ENNReal.tsum_le_tsum hloss)
  have hm : a < μ S := by
    by_contra! hn
    exact (not_lt_of_ge (hμ.trans (add_le_add hn (le_refl _)))) hbudget
  refine ⟨S, hS, hSK, hm, hB.continuousOn_iff.2 ?_⟩
  rintro _ ⟨n, rfl⟩
  refine ⟨(D n)ᶜ, (hDc n).isClosed.isOpen_compl, ?_⟩
  ext x
  constructor
  · rintro ⟨hfx, hx⟩
    exact ⟨fun hd => (hDQ n hd).2 hfx, hx⟩
  · rintro ⟨hnd, hx⟩
    rcases hSA n hx with hc | hd
    · exact ⟨(hCP n hc).2, hx⟩
    · exact (hnd hd).elim


/-- Apply the single Lusin construction to the countable product of all
measurable fixed-word observables. Thus there is one common compact, not
a different exceptional set for each word. -/
theorem lusin_countable_family [SecondCountableTopology Y]
    (μ : Measure X) [IsFiniteMeasure μ] [InnerRegularCompactLTTop μ]
    (K : Set X) (f : ℕ → X → Y) (B : ℕ → Set (ℕ → Y))
    (ε : ℕ → ℝ≥0∞) (a : ℝ≥0∞)
    (hK : IsCompact K) (hf : ∀ n, Measurable (f n))
    (hB : IsTopologicalBasis (range B))
    (hε : ∀ n, ε n ≠ 0) (hbudget : a + ∑' n, (ε n + ε n) < μ K) :
    ∃ S : Set X, IsCompact S ∧ S ⊆ K ∧ a < μ S ∧ ∀ n, ContinuousOn (f n) S := by
  let F : X → ℕ → Y := fun x n => f n x
  have hF : Measurable F := measurable_pi_lambda _ hf
  obtain ⟨S, hc, hs, hm, hcont⟩ := lusin_core μ K F B ε a hK hF hB hε hbudget
  refine ⟨S, hc, hs, hm, fun n => ?_⟩
  exact (continuous_apply n).comp_continuousOn hcont


/-- No additional numerical budget premise: choose positive losses whose
double sum is smaller than the available finite excess mass. -/
theorem exists_loss_budget {a m : ℝ≥0∞} (ha : a < m) :
    ∃ ε : ℕ → ℝ≥0∞, (∀ n, ε n ≠ 0) ∧
      a + ∑' n, (ε n + ε n) < m := by
  have hp : 0 < m - a := tsub_pos_of_lt ha
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable
    (ne_of_gt hp) (fun _ : ℕ => (2 : ℝ≥0∞)) (by simp)
  let ε : ℕ → ℝ≥0∞ := fun n => δ n
  have hb : ∑' n, (ε n + ε n) < m - a := by
    simpa [ε, two_mul] using hsum
  refine ⟨ε, fun n => ne_of_gt (ENNReal.coe_pos.2 (hδ n)), ?_⟩
  have h := ENNReal.add_lt_add_left (ne_top_of_lt ha) hb
  simpa [add_comm a (m-a), tsub_add_cancel_of_le ha.le] using h

/-- The countable common Lusin compact above any smaller mass threshold. -/
theorem lusin_family_above [SecondCountableTopology Y]
    (μ : Measure X) [IsFiniteMeasure μ] [InnerRegularCompactLTTop μ]
    (K : Set X) (f : ℕ → X → Y) (B : ℕ → Set (ℕ → Y)) (a : ℝ≥0∞)
    (hK : IsCompact K) (hf : ∀ n, Measurable (f n))
    (hB : IsTopologicalBasis (range B)) (ha : a < μ K) :
    ∃ S : Set X, IsCompact S ∧ S ⊆ K ∧ a < μ S ∧ ∀ n, ContinuousOn (f n) S := by
  obtain ⟨ε, hε, hb⟩ := exists_loss_budget ha
  exact lusin_countable_family μ K f B ε a hK hf hB hε hb


/-- Countably many measurable fixed-word observables admit a common compact
continuity set above any smaller mass threshold, in the finite inner-regular
setting. The countable product basis and summable losses are constructed,
not additional hypotheses. -/
theorem simultaneous_lusin [SecondCountableTopology Y]
    (μ : Measure X) [IsFiniteMeasure μ] [InnerRegularCompactLTTop μ]
    (K : Set X) (f : ℕ → X → Y) (a : ℝ≥0∞)
    (hK : IsCompact K) (hf : ∀ n, Measurable (f n)) (ha : a < μ K) :
    ∃ S : Set X, IsCompact S ∧ S ⊆ K ∧ a < μ S ∧ ∀ n, ContinuousOn (f n) S := by
  obtain ⟨B, hB⟩ := TopologicalSpace.exists_seq_basis (ℕ → Y)
  exact lusin_family_above μ K f B a hK hf hB ha

end DotD12Lusin
#print axioms DotD12Lusin.lusin_core

#print axioms DotD12Lusin.lusin_countable_family

#print axioms DotD12Lusin.exists_loss_budget
#print axioms DotD12Lusin.lusin_family_above

#print axioms DotD12Lusin.simultaneous_lusin
