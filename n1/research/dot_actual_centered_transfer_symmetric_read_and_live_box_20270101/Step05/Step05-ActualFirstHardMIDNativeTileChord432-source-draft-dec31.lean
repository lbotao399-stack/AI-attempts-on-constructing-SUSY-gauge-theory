import Step05ActualFirstHardSquareFourTileChord432
import Step05ActualFirstRawTiledMIDBox432
import Step05ActualFirstRawMIDTaggedPredictor432
import ActualOldSignedNativeGroupFaceRead432

/-! Exact physical hard two-link projection of the original raw
U, cut-aware native row reentry. The native MID coarse plaquette
is the two four-edge raw path transports; the four actual raw
tile chord estimate counts each literal tile. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851
open scoped BigOperators
variable (N:ℕ+)(cutF:Paper.Lattice(N*2))(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

theorem actualFirstRawMIDNativeFacePath432
    (U:Paper.GaugeField(N*2))(p:Site N.val)(i j:Fin 4):
    let x:Site(N*2).val:=(siteEquiv (N*2) cutF).symm (Paper.fineSite (siteEquiv N cutN p))
    let Ur:=sourceConfig (N*2) cutF U
    plaquetteGroup (actualFirstRawMIDConfig432 N cutN U) p i j=
      actualFirstHardPositivePath432 Ur x [i,i,j,j]*
        (actualFirstHardPositivePath432 Ur x [j,j,i,i])⁻¹:=by
  intro x Ur
  unfold actualFirstRawMIDConfig432
  rw [actualOldNativeGroupSourceFace432]
  let e:=HeldHaar.ownerSourceMulEquiv
  change e (Paper.plaquette (Paper.fermionLinks U) (siteEquiv N cutN p) i j)=_
  simp only [Paper.plaquette,Paper.fermionLinks,Paper.site_twice,actualFirstHardPositivePath432,
    Ur,sourceConfig,advance_equal,x,Equiv.apply_symm_apply]
  simp only [←e.map_inv,←e.map_mul,mul_inv_rev,mul_assoc]
  congr 1
  group

/-- Same four tile labels, now in the actual native raw
field used by registeredFirstInput, not a separate field. -/
theorem actualFirstRawMIDNativeTileChord432(U:Paper.GaugeField(N*2))(p:RegisteredFace N.val):
    let Ur:=sourceConfig (N*2) cutF U
    let i:=orderedFaceAxis p.2 0
    let j:=orderedFaceAxis p.2 1
    chord (plaquetteGroup (actualFirstRawMIDConfig432 N cutN U) p.1 i j)≤
      ∑ab:Fin 2×Fin 2,chord (plaquetteGroup Ur
        (actualFirstRawMIDTile432 N cutF cutN p ab).1 i j):=by
  intro Ur i j
  rw [actualFirstRawMIDNativeFacePath432 N cutF cutN U p.1 i j]
  let x:Site(N*2).val:=(siteEquiv (N*2) cutF).symm (Paper.fineSite (siteEquiv N cutN p.1))
  apply (actualFirstHardSquareFourTileChord432 Ur x i j).trans_eq
  have hij:i≠j:=actualFirstOrderedFaceAxesDistinct432 p.2
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two,actualFirstRawMIDTile432,actualFirstRawMIDTileOffset432,
    hardCellSite]
  simp [i,j,hij,Ne.symm hij,x,advance_equal,Paper.unitStep,Pi.add_apply]
  <;> ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstRawMIDNativeTileChord432
