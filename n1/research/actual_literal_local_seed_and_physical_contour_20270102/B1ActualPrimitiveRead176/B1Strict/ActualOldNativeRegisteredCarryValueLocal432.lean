import ActualOldNativeRegisteredInputFineValueLocal432
import ActualOldNativeRetainedSelectorValueLocalCoherent432
/-! Original coarse carry (same field W), exact local value equality
including clamp and the true retained coarse secondary selector. Outside
selector ball every compact chord test is automatic, retaining local
negative tests (not only originally successful witnesses). -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativeCurvatureChord851
 XuGap.ActualPhysicalRowsBuild851 XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
 XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1500000
variable {n m:ℕ}[NeZero n][NeZero m]
def actualOldNativeRegisteredSelectorReadSet432(R:ℝ)(f:RegisteredFace m):Finset (Link m):=by
  classical
  exact (Finset.univ.filter (fun q:RegisteredFace m=>registeredFaceDistance f q≤R)).biUnion actualOldNativeRegisteredFaceValueReads432

def actualOldNativeRegisteredCarryReadSet432(step:ActualOrdinaryHistoryStep)(R:ℕ)(Ds:ℝ)(f:RegisteredFace m):Finset (Link m):=
  actualOldNativeRegisteredSecondaryReadSet432 (R/step.L) f∪actualOldNativeRegisteredSelectorReadSet432 Ds f

theorem actualOldNativeRegisteredCarryValueLocal432(S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (v:ActualPhysicalRowScalars)(U U' Ubar Ubar':Config n)(W W' Q Q':Config m)(R:ℕ)(Ds:ℝ)
    (ht:0<v.tc)(hs:0<v.rsel)(hdelay:v.rsel*Real.log (2/v.tc)≤Ds)
    (f:RegisteredFace m)(i:Fin 2)(c:Fin 3)
    (h:∀l∈actualOldNativeRegisteredCarryReadSet432 step R Ds f,W l=W' l):
    carry ((registeredOrdinaryInput S step row v U Ubar W Q R).eval) (f,i,c)=
      carry ((registeredOrdinaryInput S step row v U' Ubar' W' Q' R).eval) (f,i,c):=by
  have hsec:∀l∈actualOldNativeRegisteredSecondaryReadSet432 (R/step.L) f,W l=W' l:=
    fun l hl=>h l (Finset.mem_union_left _ hl)
  have hco:=actualOldNativeRegisteredCoarseValueLocal432 S step row v U U' Ubar Ubar' W W' Q Q' R f i c hsec
  have hface:=actualOldNativeRegisteredFaceGroupValueLocal432 W W' f (fun l hl=>hsec l
    (Finset.mem_union_left _ (Finset.mem_union_left _ hl)))
  have hmask:=actualOldNativeRetainedSelectorValueLocalCoherent432 v.tc v.rsel Ds ht hs hdelay registeredFaceDistance
    (fun f:RegisteredFace m=>plaquetteGroup W f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1))
    (fun f:RegisteredFace m=>plaquetteGroup W' f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)) f
    (fun q hq=>actualOldNativeRegisteredFaceGroupValueLocal432 W W' q (fun l hl=>h l
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩,hl⟩))))
  let X:=registeredOrdinaryInput S step row v U Ubar W Q R
  let Y:=registeredOrdinaryInput S step row v U' Ubar' W' Q' R
  change carry X.eval (f,i,c)=carry Y.eval (f,i,c)
  unfold carry coarseCarry
  change (if i=0 then clamp v.tc (chord (plaquetteGroup W f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)))*X.eval.coarse (f,i,c)
      else if retained v.tc v.rsel registeredFaceDistance (fun q:RegisteredFace m=>chord (plaquetteGroup W q.1 (orderedFaceAxis q.2 0) (orderedFaceAxis q.2 1))) f
        then X.eval.coarse (f,i,c) else 0)=
    (if i=0 then clamp v.tc (chord (plaquetteGroup W' f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)))*Y.eval.coarse (f,i,c)
      else if retained v.tc v.rsel registeredFaceDistance (fun q:RegisteredFace m=>chord (plaquetteGroup W' q.1 (orderedFaceAxis q.2 0) (orderedFaceAxis q.2 1))) f
        then Y.eval.coarse (f,i,c) else 0)
  change X.eval.coarse (f,i,c)=Y.eval.coarse (f,i,c) at hco
  rw [hface,hmask,hco]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredCarryValueLocal432
