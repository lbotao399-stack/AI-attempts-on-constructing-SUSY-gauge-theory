import RealDensity
import RealBounded
import RealPacking

/-!
# Partitioning a target law into measures realized by single vectors
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.Realization

open Ward Energy
variable {T : Theory} {ν ρ : Measure ℝ} [IsFiniteMeasure ν] [SigmaFinite ρ]

theorem partition (b : Base T) (a : ν ≪ ρ)
    (c : ∀ s, MeasurableSet s → ((∀ x, marginal b x s = 0) ↔ ρ s = 0)) :
    ∃ (F : Set (Set ℝ)), Countable F ∧ (∀ i : F, MeasurableSet i.val) ∧
      (∀ ⦃i j : F⦄, i ≠ j → Disjoint i.val j.val) ∧ ν (⋃ i : F, i.val)ᶜ = 0 ∧
      ∀ i : F, ∃ x, marginal b x = ν.restrict i.val := by
  apply packing (fun s => ∃ x, marginal b x = ν.restrict s)
  intro s m p
  obtain ⟨x,t,u,i,r,h⟩ := find_piece a (finite b) c m p
  letI := finite b x
  obtain ⟨v,l,j,n,f,q,g,d,z⟩ := bounded_part u r h
  exact ⟨v,l.trans i,j,n,_,bounded_law b x g d z⟩

#print axioms GoT.Realization.partition
end GoT.Realization
