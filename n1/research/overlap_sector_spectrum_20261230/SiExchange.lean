import SiPartition
import SiOpen
import SiChoose
import SiDistinct

/-!
# Pairs outside null sets and disjointness of almost everywhere pure fibers
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorSymmetry SectorSpectrum SectorValue
namespace SectorSign
variable {T : Theory}

theorem pairs : PairClaim := by
  intro X t m b μ f σ p s q
  obtain ⟨A,B,u,e⟩ := partition p s q
  exact ⟨⟨A,B,u,e⟩,open_pair p s q,fun _ => choose_pair p u⟩

theorem realized : RealizationClaim := by
  intro X t m b μ f σ p s q P k
  obtain ⟨N,u,v,n⟩ := exists_measurable_superset_of_null (ae_iff.mp k)
  have j (x : X) (h : x ∉ N) : PureValue (P x) (f x) := by
    by_contra r
    exact h (u r)
  obtain ⟨⟨A,B,⟨a,b',d,_,_,z,e,l⟩,_⟩,_,w⟩ := pairs p s q
  obtain ⟨x,o,h,r,_,_,i⟩ := w N n
  have g := distinct (j _ o) (j _ h) i
  refine ⟨⟨x,r,i,g.1,g.2.1⟩,A \ N,B \ N,a.diff v,b'.diff v,
    d.mono Set.diff_subset Set.diff_subset,?_,?_,?_⟩
  · rwa [measure_diff_null n]
  · rwa [measure_diff_null n,measure_diff_null n]
  · intro y m z w
    have r := (l _ m.1 _ w.1).2.2
    have y' := distinct (j y m.2) (j z w.2) r
    exact ⟨r,y'.1,y'.2.1⟩

#print axioms SectorSign.pairs
#print axioms SectorSign.realized
end SectorSign
