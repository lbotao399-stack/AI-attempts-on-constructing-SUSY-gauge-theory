import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! A Borel choice of progressively finer approximations to a
closed solution set. The first acceptable center in a fixed
countable dense sequence is used at each step. -/
noncomputable section
open Set Filter Metric TopologicalSpace
open scoped Topology
namespace ChargeLimit.Selection

variable {X Y : Type*}
open Classical in
def first (p : X → ℕ → Prop) (x : X) : ℕ := if h : ∃ i, p x i then Nat.find h else 0

lemma first_ok (p : X → ℕ → Prop) {x : X} (h : ∃ i, p x i) : p x (first p x) := by
  classical
  rw [first,dif_pos h]
  exact Nat.find_spec h

lemma first_empty (p : X → ℕ → Prop) {x : X} (h : ¬ ∃ i, p x i) : first p x = 0 :=
  dif_neg h

lemma first_measurable [MeasurableSpace X] (p : X → ℕ → Prop)
    (h : ∀ i, MeasurableSet {x | p x i}) : Measurable (first p) := by
  classical
  have hn : MeasurableSet {x | ¬ ∃ i, p x i} := by
    simp only [not_exists,Set.setOf_forall]
    exact MeasurableSet.iInter fun i => (h i).compl
  apply measurable_to_countable'
  intro i
  have he : first p ⁻¹' {i} =
      ({x | p x i} ∩ ⋂ j < i, {x | ¬ p x j}) ∪ ({x | ¬ ∃ j, p x j} ∩ {_x : X | 0 = i}) := by
    ext x
    by_cases hh : ∃ j, p x j
    · simp [first,hh,Nat.find_eq_iff]
    · have hi : ¬p x i := fun hx => hh ⟨i,hx⟩
      simp [first,hh,hi]
      exact fun _ => not_exists.mp hh
  rw [he]
  refine ((h i).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    (h j).compl)).union (hn.inter ?_)
  by_cases hi : 0 = i <;> simp [hi]

variable [TopologicalSpace X] [MetricSpace Y] [ProperSpace Y]
    {F : Set (X × Y)}

def hit (F : Set (X × Y)) (x : X) (r : ℝ) (q : Y) : Prop :=
  ∃ y, (x,y) ∈ F ∧ dist y q ≤ r

theorem closed_hit (hF : IsClosed F) (r : ℝ) (q : Y) :
    IsClosed {x | hit F x r q} := by
  let K := closedBall q r
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let H : X × K → X × Y := fun a => (a.1,a.2.val)
  have hc : Continuous H := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have he : {x | hit F x r q} = Prod.fst '' (H ⁻¹' F) := by
    ext x
    constructor
    · rintro ⟨y,hy,hr⟩
      exact ⟨(x,⟨y,hr⟩),hy,rfl⟩
    · rintro ⟨⟨x,y⟩,hy,rfl⟩
      exact ⟨y,hy,y.property⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (hF.preimage hc)

end ChargeLimit.Selection
