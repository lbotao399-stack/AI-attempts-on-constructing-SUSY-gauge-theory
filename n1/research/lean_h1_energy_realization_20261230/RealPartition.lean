import RealSeries

/-!
# Two measures agreeing on every piece of a common partition agree everywhere
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.Realization

theorem same_measure {ι : Type} [Countable ι] {μ ν : Measure ℝ}
    {s : ι → Set ℝ} (m : ∀ i, MeasurableSet (s i))
    (d : ∀ ⦃i j⦄, i ≠ j → Disjoint (s i) (s j))
    (a : μ (⋃ i, s i)ᶜ = 0) (b : ν (⋃ i, s i)ᶜ = 0)
    (e : ∀ i, μ.restrict (s i) = ν.restrict (s i)) : μ = ν := by
  have c : MeasurableSet (⋃ i, s i) := MeasurableSet.iUnion m
  have k (ρ : Measure ℝ) (z : ρ (⋃ i, s i)ᶜ = 0) :
      ρ = Measure.sum (fun i => ρ.restrict (s i)) := by
    rw [← Measure.restrict_iUnion d m]
    have h := Measure.restrict_add_restrict_compl c (μ := ρ)
    rw [Measure.restrict_eq_zero.mpr z,add_zero] at h
    exact h.symm
  rw [k μ a,k ν b]
  exact congrArg Measure.sum (funext e)

#print axioms GoT.Realization.same_measure
end GoT.Realization
