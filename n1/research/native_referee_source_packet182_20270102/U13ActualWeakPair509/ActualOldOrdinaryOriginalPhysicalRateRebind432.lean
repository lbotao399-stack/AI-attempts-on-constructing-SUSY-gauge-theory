import ActualOldOrdinaryOriginalRatePairCompression432
/-! Exact current physical paired original product is the same
rate-pair evaluation, including original shape equivalence and
ordered lifts. Same actual Ustar/Vf/Vcolumn and chronological
Gin. No replacement residual. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {N M:ℕ}[NeZero N][NeZero M]{Read:Type}

def actualOldOrdinaryOriginalPhysicalCompressionRatePair432
    (s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)(hNM:N=s.L*M)
    (Vf Vcolumn:((Fin 4→ZMod N)×Fin 4)→SU2)(Ustar:((Fin 4→ZMod M)×Fin 4)→SU2)
    (cutF:Fin 4→ZMod N)(cutC:Fin 4→ZMod M)(η K:ℝ)
    (readF readColumn:((Fin 4→ZMod N)×Fin 4)→List Read)(readC:((Fin 4→ZMod M)×Fin 4)→List Read)
    (Gin:ℝ→ActualOldOrdinaryOriginalFineBank432 N Read)
    (rGin:∀a,0≤a→ActualOldOrdinaryOriginalPathReserve432 a (Gin a) (Gin (2*a)))
    (hGin:∀a,actualOldOrdinaryPathEndpointSupport432 (Gin a) Prod.fst Prod.fst)(z ζ:ℂ):
    ActualOldOrdinaryOriginalARatePair432 N M s.L Read:=
  let S:=actualOldOrdinaryOriginalColumnRatePair432 (N:=N) (M:=M) s.L (s.J-1) Vcolumn cutF readColumn
  let P:=actualOldOrdinaryOriginalIncomingRatePair432 tail Vf cutF η K readF
  let H:=actualOldOrdinaryOriginalOutgoingRatePair432 s.L hNM (s::tail) Ustar cutC η K readC
  let A:=actualOldOrdinaryOriginalCorrectorRatePair432 (N:=N) (M:=M) s tail ζ Vcolumn cutF readColumn
  let G:=actualOldOrdinaryOriginalGinRatePair432 Gin rGin hGin
  actualOldOrdinaryOriginalCompressionRatePair432 s.L S P G H A z ζ

theorem actualOldOrdinaryOriginalPhysicalRatePairedEq432
    (s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)(hNM:N=s.L*M)
    (Vf Vcolumn:((Fin 4→ZMod N)×Fin 4)→SU2)(Ustar:((Fin 4→ZMod M)×Fin 4)→SU2)
    (cutF:Fin 4→ZMod N)(cutC:Fin 4→ZMod M)(η K:ℝ)
    (readF readColumn:((Fin 4→ZMod N)×Fin 4)→List Read)(readC:((Fin 4→ZMod M)×Fin 4)→List Read)
    (Gin:ℝ→ActualOldOrdinaryOriginalFineBank432 N Read)
    (rGin:∀a,0≤a→ActualOldOrdinaryOriginalPathReserve432 a (Gin a) (Gin (2*a)))
    (hGin:∀a,actualOldOrdinaryPathEndpointSupport432 (Gin a) Prod.fst Prod.fst)(z ζ:ℂ)(a:ℝ):
    let C:=actualOldOrdinaryOriginalPhysicalCompressionRatePair432 s tail hNM Vf Vcolumn Ustar cutF cutC η K readF readColumn readC Gin rGin hGin z ζ
    let F:ActualOldOrdinaryOriginalCompressionPaired432 (ActualOldOrdinaryOriginalCompression432 N M) Read:=
      ⟨C.raw a,C.flat a,(C.shape a).equiv,(C.shape a).lift_eq⟩
    F=actualOldOrdinaryOriginalCompressionPairedProduct432 s tail Vf Vcolumn Ustar cutF cutC η K a readF readColumn readC (Gin a) z ζ:=by
  let S:=actualOldOrdinaryOriginalVariableColumnBank432 N M s.L (s.J-1) Vcolumn cutF readColumn a
  let Sf:=actualOldOrdinaryOriginalVariableColumnBank432 N M s.L (s.J-1) (fun _=>1) cutF readColumn a
  let P:=actualOldOrdinaryOriginalBandProjectionBank432 N tail Vf cutF η K readF 1 a
  let Pf:=actualOldOrdinaryOriginalBandProjectionBank432 N tail (fun _=>1) cutF η K readF 1 a
  let H:=actualOldOrdinaryOriginalBandProjectionBank432 M (s::tail) Ustar cutC η K readC s.L a
  let Hf:=actualOldOrdinaryOriginalBandProjectionBank432 M (s::tail) (fun _=>1) cutC η K readC s.L a
  let A:=actualOldOrdinaryOriginalContourCorrectorBank432 N M s tail ζ Vcolumn cutF readColumn a
  let Af:=actualOldOrdinaryOriginalContourCorrectorBank432 N M s tail ζ (fun _=>1) cutF readColumn a
  let hS:=actualOldOrdinaryOriginalColumnShape432 N M s.L (s.J-1) Vcolumn (fun _=>1) cutF readColumn a
  let hP:=actualOldOrdinaryOriginalBandProjectionShape432 N tail Vf (fun _=>1) cutF η K readF 1 a
  let hH:=actualOldOrdinaryOriginalBandProjectionShape432 M (s::tail) Ustar (fun _=>1) cutC η K readC s.L a
  let hA:=actualOldOrdinaryOriginalCorrectorShape432 N M s tail ζ Vcolumn (fun _=>1) cutF readColumn a
  let hG:ActualOldOrdinaryOriginalShape432 (Gin a) ((Gin a).scale 0):=⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl,fun _ _ _=>rfl,fun _ _ _=>rfl⟩
  let B:=actualOldOrdinaryOriginalColorStationaryB432 (Gin a) P
  let Bf:=actualOldOrdinaryOriginalColorStationaryB432 ((Gin a).scale 0) Pf
  let hB:=actualOldOrdinaryOriginalStationaryBShape432 hG hP
  let Hc:=ActualCountableColorPath.one.add (H.scale (-1))
  let Hcf:=ActualCountableColorPath.one.add (Hf.scale (-1))
  let hHc:ActualOldOrdinaryOriginalShape432 Hc Hcf:=(ActualOldOrdinaryOriginalShape432.refl ActualCountableColorPath.one).add (hH.scale (-1) (-1))
  let RF:=(actualOldOrdinaryOriginalColorAF432 S z).mul B
  let RFf:=(actualOldOrdinaryOriginalColorAF432 Sf 0).mul Bf
  let RG:=actualOldOrdinaryOriginalColorAG432 S z
  let RGf:=actualOldOrdinaryOriginalColorAG432 Sf 0
  let RFsharp:=((actualOldOrdinaryOriginalColorAF432 S (star z)).mul B).adj
  let RGsharp:=(actualOldOrdinaryOriginalColorAG432 S (star z)).adj
  let O:ActualCountableColorPath (ActualOldOrdinaryOriginalCompression432 N M) (ActualOldOrdinaryOriginalCompression432 N M) Read:=ActualCountableColorPath.one.scale (-ζ)
  let build(w:ℂ):ActualOldOrdinaryOriginalCompressionPaired432 (ActualOldOrdinaryOriginalCompression432 N M) Read:=by
    let RFsharpf:=((actualOldOrdinaryOriginalColorAF432 Sf w).mul Bf).adj
    let RGsharpf:=(actualOldOrdinaryOriginalColorAG432 Sf w).adj
    let hRF:ActualOldOrdinaryOriginalShape432 RF RFf:=(actualOldOrdinaryOriginalColorAFShape432 hS z 0).mul hB
    let hRG:ActualOldOrdinaryOriginalShape432 RG RGf:=actualOldOrdinaryOriginalColorAGShape432 hS z 0
    let hRFsharp:ActualOldOrdinaryOriginalShape432 RFsharp RFsharpf:=((actualOldOrdinaryOriginalColorAFShape432 hS (star z) w).mul hB).adj
    let hRGsharp:ActualOldOrdinaryOriginalShape432 RGsharp RGsharpf:=(actualOldOrdinaryOriginalColorAGShape432 hS (star z) w).adj
    let hZ:=((hRF.mul hP).mul hRFsharp).add ((hRG.mul hHc).mul hRGsharp)
    let hI:ActualOldOrdinaryOriginalShape432 O O:=(ActualOldOrdinaryOriginalShape432.refl ActualCountableColorPath.one).scale (-ζ) (-ζ)
    let hp:=(hZ.add hI).mul hA
    exact ⟨_,_,hp.equiv,hp.lift_eq⟩
  change build 0=build (star 0)
  exact congrArg build (show (0:ℂ)=star 0 by simp)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalPhysicalCompressionRatePair432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalPhysicalRatePairedEq432
