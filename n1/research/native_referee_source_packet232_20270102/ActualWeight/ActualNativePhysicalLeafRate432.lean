import ActualNativeStrengthenedWeightAlgebra432
import ActualNativePhysicalBareBlockReach432
import ActualNativePhysicalFinePathReach432
import ActualNativePhysicalBandReach432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualReplicaParent851
open scoped Matrix BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}

/-- Actual fixed finite bare site block with identical physical hull,
matrix coefficient, lift and Unit label, changing only exp price. -/
theorem actualNativePhysicalBareBlockRate432(A:Op n)(rad:ℕ)(rm:Link n→List Read)(stride:ℕ)(a ν:ℝ):
    actualNativeStrengthenedWeight432 (actualOldNativeBarePhysicalBlockBank432 A rad rm stride a)
      (fun _ _ _=>(stride:ℝ)*(32*(2*rad+5:ℕ)^4:ℝ)) ν=
      actualOldNativeBarePhysicalBlockBank432 A rad rm stride (a+ν):=by
  unfold actualNativeStrengthenedWeight432 actualOldNativeBarePhysicalBlockBank432
  congr 1
  funext i j p
  rw [←Real.exp_add]
  congr 1
  ring

/-- Same actual ordered complete Draw column, no changed cut/AP or
frame/field. Only original signed path length weight is strengthened. -/
theorem actualNativePhysicalSmoothRate432(L:ℕ)(hL:0<L)(hn:n=L*m)(U:Config n)
    (cut:NativeSite n)(rm:Link n→List Read)(a ν:ℝ):
    actualNativeStrengthenedWeight432 (actualOldNativeSmoothColorColumn432 L hL hn U cut rm a)
      (fun _ _ p=>(actualOldNativeSmoothPathRoute432 L p).length) ν=
      actualOldNativeSmoothColorColumn432 L hL hn U cut rm (a+ν):=by
  unfold actualNativeStrengthenedWeight432 actualOldNativeSmoothColorColumn432
  congr 1
  funext i j p
  rw [←Real.exp_add]
  congr 1
  ring

/-- Same actual centered corrector Fourier coefficient and exact
physical canonical route including all signed reads. -/
theorem actualNativePhysicalCorrectorRate432(W L:ℕ)(hW:0<W)(hL:0<L)(hn:n=L*m)
    (ζ:ℂ)(U:Config n)(cut:NativeSite n)(rm:Link n→List Read)(a ν:ℝ):
    actualNativeStrengthenedWeight432 (actualOldNativeCompressionCorrector432 W L hW hL hn ζ U cut rm a)
      (fun i j p=>(canonicalRoute (actualOldNativeCompressionLift432 L hL i j p)).length) ν=
      actualOldNativeCompressionCorrector432 W L hW hL hn ζ U cut rm (a+ν):=by
  unfold actualNativeStrengthenedWeight432 actualOldNativeCompressionCorrector432
  congr 1
  funext i j p
  rw [←Real.exp_add]
  congr 1
  ring

theorem actualNativePhysicalBandTransportRate432(F:LiftVector→Fin 4→Fin 4→ℂ)(U:Config m)
    (cut:NativeSite m)(rm:Link m→List Read)(stride:ℕ)(a ν:ℝ):
    actualNativeStrengthenedWeight432 (actualOldNativeBandTransport432 F U cut rm stride a)
      (fun _ _ p=>(stride:ℝ)*(actualOldNativeBandRoute432 p).length) ν=
      actualOldNativeBandTransport432 F U cut rm stride (a+ν):=by
  unfold actualNativeStrengthenedWeight432 actualOldNativeBandTransport432
  congr 1
  funext i j p
  rw [←Real.exp_add]
  congr 1
  ring

theorem actualNativePhysicalBandErrorRate432(F:LiftVector→Fin 4→Fin 4→ℂ)(U:Config m)
    (cut:NativeSite m)(η K:ℝ)(rm:Link m→List Read)(stride:ℕ)(a ν:ℝ):
    actualNativeStrengthenedWeight432 (actualOldNativeBandError432 F U cut η K rm stride a)
      (fun _ _ p=>(stride:ℝ)*((actualOldNativeBandJoinedRoute432 p.1).length+(actualOldNativeBandComparisonRoute432 p.1).length)) ν=
      actualOldNativeBandError432 F U cut η K rm stride (a+ν):=by
  unfold actualNativeStrengthenedWeight432 actualOldNativeBandError432
  congr 1
  funext i j p
  rw [←Real.exp_add]
  congr 1
  ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalBareBlockRate432
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalSmoothRate432
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalCorrectorRate432
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalBandTransportRate432
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalBandErrorRate432
