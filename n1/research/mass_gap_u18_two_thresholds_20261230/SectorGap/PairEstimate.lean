import SectorGap.PairPath
import PhysicalSector.Positive

/-!
# Remove the finite sign from the remaining pair estimate

Use the flat overlap argument transported to the all-site magnetic
background. This gives pointwise strict positivity of the original
vacuum integral in every finite box. A uniform insertion margin remains.
-/
noncomputable section
open Filter LatticeGap LatticeGap.Xi
namespace SectorGap

variable {P : Programme} {X : Auxiliary P}

theorem magnetic (X : Auxiliary P) (i N : ℕ) : 0 < partition X i N :=
  PhysicalSector.magnetic_positive (X.lattice N) (P.tr.β i N)

def MarkedLower (X : Auxiliary P) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ᶠ N in atTop,
    c * partition X i N ≤ inserted X i N

theorem MarkedLower.pair (a : MarkedLower X) : LatticeDag.Xi.TwistedPair X := by
  obtain ⟨c,hc,h⟩ := a
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with i hi
  exact hi.mono fun N n => ⟨magnetic X i N,n⟩

theorem marked_iff : MarkedLower X ↔ LatticeDag.Xi.TwistedPair X := by
  refine ⟨MarkedLower.pair,?_⟩
  rintro ⟨c,hc,h⟩
  exact ⟨c,hc,h.mono fun _ hi => hi.mono fun _ k => k.2⟩

end SectorGap

#print axioms SectorGap.magnetic
#print axioms SectorGap.marked_iff
#print axioms SectorGap.MarkedLower.pair
