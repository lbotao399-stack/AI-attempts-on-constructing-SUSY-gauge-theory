import XuGap.Sprint18DeckSigns
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Algebra.Group.Basic

/-!
A test for equality of the entire array presented to the deterministic
repair program at fixed raw links. The detector is a closed orbit of
the full frame group. It need not be seen by an individual output.
-/

namespace XuGap.Sprint18

open MeasureTheory
noncomputable section

variable {V : Type*} {E : V → V → Type*} {G : Type*} [Group G] {r : V}

abbrev Key (E : V → V → Type*) := Σ x, Σ y, E x y

def seen (U : Field E G) (g : V → G) (i : Key E) := gauge g U i.2.2

theorem seen_action (U : Field E G) (h g : V → G) :
    seen (gauge h U) g = seen U (g * h) := by
  funext i
  simp only [seen, gauge, Pi.mul_apply]
  group

theorem seen_overlap (A P : Field E G) (g h : V → G) (he : seen P g = seen A h) :
    P = gauge (g⁻¹ * h) A := by
  funext x y e
  have he' := congrFun he ⟨x, y, e⟩
  simp only [seen, gauge] at he'
  simp only [gauge, Pi.mul_apply, Pi.inv_apply]
  calc
    _ = (g x)⁻¹ * (g x * P e * (g y)⁻¹) * g y := by group
    _ = _ := by rw [he']; group

theorem compact_detector [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] (A : Field E G) :
    IsClosed (Set.range (seen A)) := by
  apply IsCompact.isClosed
  apply isCompact_range
  apply continuous_pi
  intro i
  exact ((continuous_apply i.1).mul continuous_const).mul (continuous_apply i.2.1).inv

variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

theorem measurable_seen (A : Field E G) : Measurable (seen A) := by
  apply measurable_pi_lambda
  intro i
  exact ((measurable_pi_apply i.1).mul_const _).mul (measurable_pi_apply i.2.1).inv

variable [Fintype V] (μ : Measure G) [IsProbabilityMeasure μ]

def framedLaw (U : Field E G) :=
  Measure.map (seen U) (Measure.pi fun _ : V => μ)

/-- One translated frame per physical site suffices, even for a program
which sees the entire input simultaneously. -/
theorem law_gauge [Measure.IsMulRightInvariant μ] (A : Field E G) (h : V → G) :
    framedLaw μ (gauge h A) = framedLaw μ A := by
  have he : seen (gauge h A) = seen A ∘ (· * h) := funext (seen_action A h)
  unfold framedLaw
  rw [he, ← Measure.map_map (measurable_seen A) (measurable_mul_const h),
    map_mul_right_eq_self]

theorem cover_law [Measure.IsMulRightInvariant μ] (D : Deck G) (s : V → Sheet)
    (U : Field E G) :
    framedLaw μ (cover D s U) = framedLaw μ (corrected D s U) := by
  rw [← corrected_ordinary D s U, law_gauge]

/-- All exogenous data can be held fixed here. This uses a common
program, including every weight that is a function of its framed input. -/
theorem full_program_law [Measure.IsMulRightInvariant μ]
    {Y : Type*} [MeasurableSpace Y] (run : (Key E → G) → Y) (hr : Measurable run)
    (A P : Field E G) (T : Routes E r) (k : G)
    (he : ∀ ⦃u v⦄ (e : E u v), based T P e = k * based T A e * k⁻¹) :
    (Measure.pi fun _ : V => μ).map (run ∘ seen P) =
      (Measure.pi fun _ : V => μ).map (run ∘ seen A) := by
  obtain ⟨h, _, hp⟩ := (based_iff T A P k).mp (fun {_ _} e => he e)
  rw [← Measure.map_map hr (measurable_seen P), ← Measure.map_map hr (measurable_seen A)]
  exact congrArg (Measure.map run) (hp.symm ▸ law_gauge μ A h : framedLaw μ P = framedLaw μ A)

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [OpensMeasurableSpace (Key E → G)]

/-- When a single gauge is impossible the conditional input laws are
separated at full mass by an explicit closed set. -/
theorem separated_laws (A P : Field E G) (hn : ¬ ∃ h, P = gauge h A) :
    framedLaw μ A (Set.range (seen A)) = 1 ∧ framedLaw μ P (Set.range (seen A)) = 0 := by
  have hm := (compact_detector A).measurableSet
  have ha : (seen A) ⁻¹' (Set.range (seen A)) = Set.univ := by
    ext g
    exact iff_of_true (Set.mem_range_self g) (Set.mem_univ g)
  have hp : (seen P) ⁻¹' (Set.range (seen A)) = ∅ := by
    ext g
    rw [Set.mem_empty_iff_false, iff_false]
    rintro ⟨h, he⟩
    exact hn ⟨_, seen_overlap A P g h he.symm⟩
  unfold framedLaw
  rw [Measure.map_apply (measurable_seen A) hm, Measure.map_apply (measurable_seen P) hm,
    ha, hp, measure_univ, measure_empty]
  exact ⟨rfl, rfl⟩

/-- Sharp finite criterion for the conditional Haar array. The conjugator
is shared, including across repeated sites and parallel edges. -/
theorem law_iff [Measure.IsMulRightInvariant μ] (A P : Field E G) (T : Routes E r) :
    framedLaw μ P = framedLaw μ A ↔
      ∃ k : G, ∀ ⦃u v⦄ (e : E u v), based T P e = k * based T A e * k⁻¹ := by
  constructor
  · intro he
    have hex : ∃ h, P = gauge h A := by
      by_contra hn
      obtain ⟨h1, h0⟩ := separated_laws μ A P hn
      rw [he, h1] at h0
      exact one_ne_zero h0
    obtain ⟨h, hp⟩ := hex
    refine ⟨h r, ?_⟩
    intro u v e
    exact (based_iff T A P (h r)).mpr ⟨h, rfl, hp⟩ e
  · rintro ⟨k, hk⟩
    obtain ⟨h, _, rfl⟩ := (based_iff T A P k).mp (fun {_ _} e => hk e)
    exact law_gauge μ A h

end
end XuGap.Sprint18

#print axioms XuGap.Sprint18.seen_action
#print axioms XuGap.Sprint18.seen_overlap
#print axioms XuGap.Sprint18.compact_detector
#print axioms XuGap.Sprint18.measurable_seen
#print axioms XuGap.Sprint18.law_gauge
#print axioms XuGap.Sprint18.cover_law
#print axioms XuGap.Sprint18.full_program_law
#print axioms XuGap.Sprint18.separated_laws
#print axioms XuGap.Sprint18.law_iff
