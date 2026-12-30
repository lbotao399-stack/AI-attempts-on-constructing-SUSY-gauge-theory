import TwnClaim
import TwnRead
import TwnOdd

/-!
# A single almost-everywhere assertion for the entire smooth-domain comparison
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal ENNReal
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors
open TopologicalSpace
namespace ReconstructedSectors
variable {T : Theory}

variable {F G : Sector T} {U : F.H ≃ₗᵢ[ℂ] G.H}

theorem matches_of_sends (h : LabelSpaces T) (f : Fields F.theory) (g : Fields G.theory)
    (r : Relativity F.theory) (t : Relativity G.theory) (s : Sends F G U) :
    Matches F G U := by
  have m := translation h f g s
  refine ⟨s,sends_vacuum s,m,lorentz h f r t s,smooth_iff m,fun v w d =>
    ⟨fun V u => sends_fields h f g s V u v w d,fun μ => sends_momentum h f g s μ v w d,
      sends_energy h f g s v w d,fun a b α => sends_charges h f s a b α v w d⟩⟩

theorem number_pull (m : Matches F G U) (n : NoNumber F.theory) : NoNumber G.theory := by
  intro V c e
  apply n V c
  intro t v
  let w : G.U.smooth := ⟨U v,(m.2.2.2.2.1 v).mpr v.property⟩
  apply Subtype.ext
  apply U.injective
  have z := (m.2.2.2.2.2 v w rfl).1 V t
  have i := e t w
  rw [Submodule.coe_smul,map_smul]
  exact z.trans (congrArg (fun u : G.U.smooth => (u : G.H)) i)

theorem reverse_sends (s : Sends F G U) : Sends G F U.symm := by
  intro X
  rw [← s X,U.symm_apply_apply]

theorem twins : TwinsClaim := by
  intro T h C F G f g
  filter_upwards [f.fields,g.fields,f.relativity,g.relativity,readings_unique h f g]
    with x a b r t e
  obtain ⟨U,u,_⟩ := unitary_of_readings (F := F x) (G := G x) h a b e
  have m := matches_of_sends h a b r t u
  have k := matches_of_sends h b a t r (reverse_sends u)
  exact ⟨e,⟨U,m,fun _ v => sends_ext h a v.1 u⟩,number_pull m, number_pull k⟩

#print axioms ReconstructedSectors.matches_of_sends
#print axioms ReconstructedSectors.number_pull
#print axioms ReconstructedSectors.reverse_sends
#print axioms ReconstructedSectors.twins
end ReconstructedSectors
