import RealCarrier

/-!
# Finding a positive piece dominated by a member of a family of measures
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.Realization

variable {ν ρ : Measure ℝ} [IsFiniteMeasure ν] [SigmaFinite ρ]
variable {ι : Type} {μ : ι → Measure ℝ}

theorem find_piece (a : ν ≪ ρ) (finite : ∀ i, IsFiniteMeasure (μ i))
    (k : ∀ s, MeasurableSet s → ((∀ i, μ i s = 0) ↔ ρ s = 0))
    {s : Set ℝ} (m : MeasurableSet s) (p : ν s ≠ 0) :
    ∃ (i : ι) (t : Set ℝ), MeasurableSet t ∧ t ⊆ s ∧ ν t ≠ 0 ∧ ν.restrict t ≪ μ i := by
  have b := m.inter (measurable_carrier ν ρ)
  have n : ¬ ∀ i, μ i (s ∩ carrier ν ρ) = 0 :=
    fun h => p ((carrier_null a m).mpr ((k _ b).mp h))
  obtain ⟨i,h⟩ := not_forall.mp n
  letI := finite i
  have c : μ i ≪ ρ :=
    Measure.AbsolutelyContinuous.mk (fun t mt ht => (k t mt).mpr ht i)
  have u := m.inter (measurable_carrier (μ i) ρ)
  refine ⟨i,_,u,inter_subset_left,?_,piece_ac a c inter_subset_right⟩
  intro z
  apply h
  rw [carrier_null c b, inter_right_comm]
  exact (carrier_null a u).mp z

#print axioms GoT.Realization.find_piece
end GoT.Realization
