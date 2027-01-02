import ActualOldOrdinaryOriginalAlignedRepair432
import ActualOldNativeOrderedPlaquetteChord432
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualNativeCanonicalLiftPath851
set_option maxHeartbeats 500000
variable {N M:ℕ}[NeZero N][NeZero M]

theorem actualOldOrdinaryOriginalAlignedAdmission432
    (L:ℕ)(hL:0<L)(hNM:N=L*M)(Ustar:Config M)(V Vstar:Config N)
    (F:ActualOldOrdinaryOriginalAuxiliaryForest432 N)(d η ε:ℝ)(hd:0≤d)(hη:0≤η)
    (hε:η+8*d≤ε)(χ:ℝ→ℝ)(hχ:∀s,0≤χ s∧χ s≤1)
    (hRoots:∀v:Site M,F.root (fineCenter L hL hNM v)=fineCenter L hL hNM v)
    (hU:∀v:Site M,∀i j:Fin 4,i≠j→chord (plaquetteGroup Ustar v i j)≤η):
    let g:=actualOldOrdinaryOriginalAuxiliaryUndoFrame432 V F
    let raw:=repairedFine L Ustar V g d χ
    let c:Fin 4→ZMod N:=fun _=>(((L-1)/2:ℕ):ZMod N)
    let W:=actualOldOrdinaryOriginalShiftConfig432 c raw
    let Vf:=actualOldOrdinaryOriginalShiftConfig432 c (actualOldOrdinaryOriginalAlignedFine432 L Ustar V Vstar F d χ)
    (∀v:Site M,g (fineCenter L hL hNM v)=1) ∧
    (∀v:Site N,∀i j:Fin 4,chord (plaquetteGroup raw v i j)≤ε) ∧
    (∀l:(Fin 4→ZMod N)×Fin 4,actualOldNativeRelativeChord432
       (actualOldOrdinaryOriginalTupleField432 Vf l) (actualOldOrdinaryOriginalTupleField432 W l)≤ε):=by
  intro g raw c W Vf
  refine ⟨?_,?_,?_⟩
  · intro v
    exact actualOldOrdinaryOriginalAuxiliaryUndoFrameRoot432 V F _ (hRoots v)
  · intro x
    apply actualOldNativeOrderedPlaquetteChord432 raw x ε (by linarith)
    intro i j h
    exact (repairedFinePlaquette L hNM Ustar V g η d hη hd χ hχ hU x i j h.ne).trans hε
  · intro l
    exact (actualOldOrdinaryOriginalAlignedShiftedLinkCap432 L Ustar V Vstar F d hd χ hχ c l).trans (by linarith)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalAlignedAdmission432
