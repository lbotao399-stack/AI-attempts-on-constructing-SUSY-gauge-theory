import TwistedVacuum.Expectation

/-! Measurability with a compact bound survives finite products and continuous observations. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory
variable {X Y E H : Type} [MeasurableSpace X] [MeasurableSpace Y]
variable [TopologicalSpace E] [MeasurableSpace E] [TopologicalSpace H] [MeasurableSpace H]

structure Tame (f : X → E) : Prop where
  read : Measurable f
  bound : ∃ K : Set E, IsCompact K ∧ ∀ x, f x ∈ K

theorem Tame.pull {f : X → E} (h : Tame f) {p : Y → X} (hp : Measurable p) :
    Tame (fun y => f (p y)) := by
  obtain ⟨K,hK,b⟩ := h.bound
  exact ⟨h.read.comp hp,K,hK,fun _ => b _⟩

theorem Tame.pair {f : X → E} (h : Tame f) {g : X → H} (k : Tame g) :
    Tame (fun x => (f x,g x)) := by
  obtain ⟨K,hK,b⟩ := h.bound
  obtain ⟨L,hL,c⟩ := k.bound
  exact ⟨h.read.prodMk k.read,K ×ˢ L,hK.prod hL,fun x => ⟨b x,c x⟩⟩

theorem Tame.act [OpensMeasurableSpace E] [BorelSpace H]
    {f : X → E} (h : Tame f) {g : E → H} (k : Continuous g) :
    Tame (fun x => g (f x)) := by
  obtain ⟨K,hK,b⟩ := h.bound
  exact ⟨k.measurable.comp h.read,g '' K,hK.image k,fun x => ⟨_,b x,rfl⟩⟩

theorem tame_id [CompactSpace E] : Tame (fun x : E => x) :=
  ⟨measurable_id,Set.univ,isCompact_univ,fun _ => Set.mem_univ _⟩

theorem tame_pi {J : Type} {c : J → X → E}
    (h : ∀ j, Tame (c j)) : Tame (fun x j => c j x) := by
  choose K b u using fun j => (h j).bound
  exact ⟨measurable_pi_lambda _ (fun j => (h j).read),_,
    isCompact_pi_infinite b,fun x j => u j x⟩

theorem tame_scalar {c : X → ℂ} (h : Measurable c) (k : ∃ C : ℝ, ∀ x, ‖c x‖ ≤ C) :
    Tame c := by
  obtain ⟨C,b⟩ := k
  exact ⟨h,Metric.closedBall 0 C,isCompact_closedBall _ _,fun x => by
    simpa [Metric.mem_closedBall] using b x⟩

theorem Tame.integrable {W : Type} [NormedAddCommGroup W] [MeasurableSpace W]
    [BorelSpace W] [SecondCountableTopology W] {f : X → W}
    (h : Tame f) (μ : Measure X) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨K,hK,b⟩ := h.bound
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (f := id) continuousOn_id
  exact (integrable_const C).mono' h.read.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => hC _ (b x))

#print axioms PairedWords.Tame
#print axioms PairedWords.Tame.pull
#print axioms PairedWords.Tame.pair
#print axioms PairedWords.Tame.act
#print axioms PairedWords.tame_id
#print axioms PairedWords.tame_pi
#print axioms PairedWords.tame_scalar
#print axioms PairedWords.Tame.integrable

end PairedWords
end
