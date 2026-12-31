import HgmPair

/-!
# The variance bound for all decompositions and all Schwartz profiles
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SectorMoments

theorem variance : VarianceClaim := by
  intro T D b d m h W V f mf
  have r := bound b d (prod_approx b d h W V) f mf
  have e : (fun x => gram (D.F x) h W V) =ᵐ[D.μ]
      fun x => ⟪((D.F x).Ω : (D.F x).H),productVector (D.F x) h W V⟫_ℂ :=
    (good_fields d).mono (fun _ a => gram_eq a h W V)
  have z := e.fun_comp (fun u => ‖u - ⟪(T.Ω : T.H),productVector (whole T) h W V⟫_ℂ‖ ^ 2)
  unfold varianceBound
  rw [gram_eq (F := whole T) b h W V]
  exact ⟨r.1.congr e.symm,(integral_congr_ae e).trans r.2.1,
    r.2.2.1.congr z.symm,(integral_congr_ae z).le.trans r.2.2.2⟩

#print axioms SectorMoments.variance
end SectorMoments
