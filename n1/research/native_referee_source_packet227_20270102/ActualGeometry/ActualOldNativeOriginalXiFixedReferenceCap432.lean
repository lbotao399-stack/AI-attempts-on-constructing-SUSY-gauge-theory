
import Step05ActualOriginalEndpointAncestry432
import ActualOldNativeOriginalPeriodicMeshAdapter432
import ActualOldNativeOriginalRepairGeomFromMeshes432
import ActualOldNativeOriginalRepairLocalNet432
import ActualOldNativeOriginalGeneratedReferenceCap432
namespace XuGap.ActualRepairRectCuts432
open ActualNativeFaceSelectorBall851 ActualRepairInstructionOrbit851
 ActualRepairReferenceCell851 ActualRepairReferenceSchedule851
 ActualRepairReferenceGenerated851 ActualRepairLocalNet851
 ActualFiniteSU2OverlapU01 ActualRepairCompactAngle851 ActualNativeCurvatureChord851 ActualU1GaugeAdmissionU01
noncomputable section
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance (n:ℕ)[NeZero n]:NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩

/-- Original ξ → actual bounded periodic rectangular cells → exact
fixed ordered oriented net → five rank repairs. The maximum radius,
cell minimum width, net and all rank prices are chosen before period
and raw field from η alone. No independent hGeom, hWidth or fitted
gauge-frame input occurs. -/
theorem actualOriginalXiFixedReferenceCap432 (η:ℝ)(hη:0<η):
    ∃(C0 H:ℕ)(R:ℕ  →  ℝ)(s:Finset SU2),
    ∃h0:0<C0,∃hH:0<H,∃hRoom:2*C0*(16*4001^4+1)≤H,
      ∀ (n:ℕ) [NeZero n] (hLarge:2000*H<n)
      (ξ:DisplacementFields (n:=n) (384*(1000*H))×ScaledMarks n PhysicalSignedTagGroup)
      (hξ:0 < instructionLaw (384*(1000*H)) ξ)
      (U:ActualFiniteSU2OverlapU01.Config n)(x:ActualFiniteSU2OverlapU01.Site n)(j i:Fin 4),
      let orig:=actualOriginalCubes432 H C0 hH h0 hRoom ξ hξ
      let G:=actualOriginalPeriodicStratification432 H C0 hH h0 (by omega) hRoom ξ hξ
      let Cpx:=actualPeriodicCellComplex432 (1000*H) ξ orig G
      let rank:=actualPeriodicDimensionRank432 (1000*H) ξ orig
      let net:=actualOriginalPhysicalOrderedCellNet432 (1000*H) ξ orig s
      chord (plaquetteGroup (generatedReference Cpx U (1/(C0:ℝ)) (fun k=>R k/C0) rank net 5) x j i)≤η:=by
  classical
  let κNat:ℕ:=2*(16*4001^4+1)
  let κ:ℝ:=κNat
  have hκ:0≤κ:=by dsimp [κ];positivity
  obtain ⟨R,C0,h0,hGeom⟩:=actualRepairScheduleGeometryFromMeshes432 κ η hκ hη
  let H:=κNat*C0
  have hκN:0<κNat:=by dsimp [κNat];positivity
  have hH:0<H:=Nat.mul_pos hκN h0
  have hRoom:2*C0*(16*4001^4+1)≤H:=by
    dsimp only [H,κNat]
    rw [Nat.mul_assoc 2 C0 (16*4001^4+1), Nat.mul_comm C0 (16*4001^4+1), ←Nat.mul_assoc 2 (16*4001^4+1) C0]
  obtain ⟨s,hs⟩:=actualCompactGroupNet (1/(C0:ℝ)) (by positivity)
  refine ⟨C0,H,R,s,h0,hH,hRoom,?_⟩
  intro n inst hLarge ξ hξ U x j i
  dsimp
  let orig:=actualOriginalCubes432 H C0 hH h0 hRoom ξ hξ
  let G:=actualOriginalPeriodicStratification432 H C0 hH h0 (by omega) hRoom ξ hξ
  let Cpx:=actualPeriodicCellComplex432 (1000*H) ξ orig G
  let rank:=actualPeriodicDimensionRank432 (1000*H) ξ orig
  let net:=actualOriginalPhysicalOrderedCellNet432 (1000*H) ξ orig s
  let owner:=actualVertexOwner432 (1000*H) ξ orig G
  let vert:=actualRepairPeriodicVerts432 (1000*H) ξ orig
  let P:=fun c:ActualPeriodicCell432 (1000*H) ξ orig=>standardRectLift432 c.val
  let mesh:=fun c=>actualRepairPeriodicOneMesh432 (1000*H) ξ orig G (by omega) c
  obtain ⟨ha,hR,hPrice,hG⟩:=hGeom C0 le_rfl
  have hWidthLo:∀ c j,j∈active (P c) → (C0:ℤ)≤(P c).hi j-(P c).lo j:=by
    intro c j hj
    exact actualOriginalRetainedPositiveWidth432 H C0 hH h0 hRoom hLarge ξ hξ c.val c.property j hj
  have hWidthHi:∀ c j,j∈active (P c) → (actualBoundaryWidth432 (P c) j:ℝ)≤4*κ*C0:=by
    intro c j _
    have hh:=standardWidthBound432 c.val j
    have hZ:((actualBoundaryWidth432 (P c) j:ℕ):ℤ)=(P c).hi j-(P c).lo j:=
      Int.toNat_of_nonneg (sub_nonneg.mpr ((P c).ordered j))
    have hB:(actualBoundaryWidth432 (P c) j:ℝ)≤4*(H:ℝ):=by
      exact_mod_cast (show (actualBoundaryWidth432 (P c) j:ℤ)≤4*(H:ℤ) by rw [hZ]; exact hh)
    have hK:(H:ℝ)=κ*C0:=by simp [H,κ]
    simpa only [hK,mul_assoc] using hB
  have hRank:∀ c e,e∈Cpx.closure c → Cpx.owns e≠c → rank (Cpx.owns e)<rank c:=
    actualPeriodicDimensionRankLower432 (1000*H) ξ orig G
  have hTop:∀ c,rank c<5:=by
    intro c
    have hh:dim (P c)≤4:=(Finset.card_le_univ (active (P c))).trans_eq (by simp)
    exact lt_of_le_of_lt hh (by decide)
  have hNet:∀ c (g:ActualFiniteSU2OverlapU01.Site n → SU2),∃f∈net c,∀ x∈vert c,chord (g x*(f x)⁻¹)≤1/(C0:ℝ):=
    actualRepairPeriodicPhysicalNetApprox432 (1000*H) ξ orig s _ (fun u=>by
      obtain ⟨v,hv,hlt⟩:=hs u
      exact ⟨v,hv,hlt.le⟩)
  have hh:=hG n (ActualPeriodicCell432 (1000*H) ξ orig) Cpx rank owner vert P mesh net
    (fun _=>rfl) hWidthLo hWidthHi
    (actualRepairPeriodicVertexRank432 (1000*H) ξ orig G)
    (actualRepairPeriodicVertexStrict432 (1000*H) ξ orig G) hRank hNet U
  exact generatedReferenceCap Cpx U (1/(C0:ℝ)) (fun k=>R k/C0) ha hR rank net hRank hh 5 hTop η hPrice x j i

#print axioms actualOriginalXiFixedReferenceCap432
end
end XuGap.ActualRepairRectCuts432
