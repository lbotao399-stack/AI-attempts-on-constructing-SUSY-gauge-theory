import HgmClaim
import HgmWord
import HgmSum

/-!
# The Gram observable is the vacuum reading of the double word
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SectorMoments

variable {T : Theory} {D : Decomposition T} {m : ℕ}

theorem gram_eq {F : Sector T} (b : Fields F.theory) (h : Fin m → Test) (W V : T.L) :
    gram F h W V = ⟪(F.Ω : F.H),productVector F h W V⟫_ℂ := by
  rw [gram,productVector,inner_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have d := inner_word F b [(V,h j)] [(W,h j)]
  simpa only [LatticeDag.Sectors.word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using d

theorem prod_approx (b : Fields T) (d : Decomposes D) (h : Fin m → Test) (W V : T.L) :
    Approx D (productVector (whole T) h W V) (fun a => productVector (D.F a) h W V) :=
  approx_sum _ _ (fun j => word_approx b d (doubleWord T W V (h j)))

#print axioms SectorMoments.gram_eq
#print axioms SectorMoments.prod_approx
end SectorMoments
