import TrfApply
import HrtEnd

/-!
# Fixed-time comparisons supply the sector field of the quarter-turn inputs
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace HeatLimit

open GoT GoT.Theory LatticeDag.Sectors LatticeDag.Split LatticeDag.Construct
open LatticeDag.BoundsSplit ReconstructedSectors LatticeGap.Xi LatticeDag.NameList LatticeOpen

open LatticeDag.FieldNodes SourcedLimits LinearJets LatticeDag.RingSplit.FreeModel

open Recon.Quarter

open FrameRotation SectorTests

theorem grid : ToGridClaim := by
  intro P op D X n o choice g r m q c a h b
  have l := common_lattice g r m c a h
  have y : TurnInputs P op D X n o := by
    refine ⟨h.filledCells,h.manyFields,h.reflectionPositive,h.derivatives,h.wordRotation,
      h.latticeRotations,h.fluxFormula,?_,h.fixedFrame,h.runningWitness,h.expansionBound,
      h.wardBeside,h.stressWard,h.rSquareHalf,h.halfMultiplet,h.latticeCharge,
      h.twistedPair,h.periodicEstimate,h.periodicDerivative,h.nullInP,h.sameExpansion⟩
    intro G t th
    have f := common_facts choice g l q h th.toWords
    have k : LatticeFacts (withLimit P t) ⟨opsOf op,G⟩ :=
      ⟨f.points,f.trans,f.rot,f.der,f.refl,f.bound⟩
    exact fixed_chosen k th.chosen (b G t th)
  exact ⟨y,quarter_programme choice g r m q c a y⟩

#print axioms HeatLimit.grid
end HeatLimit
