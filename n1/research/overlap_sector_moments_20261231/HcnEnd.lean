import HcnError
import HbsEnd

/-!
# A common scale subsequence for almost every sector and every pair of labels
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SectorMoments

theorem concentrate : ConcentrationClaim := by
  intro T D V ι a b c m e h L A t d r s
  let z := fun q (p : ι × ι) x => entry (D.F x) (h q) (L q) e p.1 p.2
  let w := fun q (p : ι × ι) => entry (whole T) (h q) (L q) e p.1 p.2
  have v := vanishing e h L t d s
  obtain ⟨q,hq,g⟩ := finite_table (μ := D.μ) z w (fun p => (v p.1 p.2).1) (fun p => (v p.1 p.2).2)
  refine ⟨q,hq,?_⟩
  filter_upwards [g] with x hx
  apply table (D.F x) e (h ∘ q) (L ∘ q) A
  intro i j
  have u := (hx (i,j)).add ((r i j).comp hq.tendsto_atTop)
  simpa only [z,w,Function.comp_apply,sub_add_cancel,zero_add] using u

#print axioms SectorMoments.concentrate
end SectorMoments
