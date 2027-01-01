import ActualOldNativeCoarseBoundarySet432
import ActualOldNativeAffectedAnchorCount432
import OriginalActualCenteredCellDigitCore851

/-! Literal original enlarged physical fine Box via native centered
parent ball. Count each actual physical face once, six positive
orientations. Row ≤6 L^4(2R+1)^4, column ≤6(2R+1)^4, neither
an assumed volume estimate nor raw fine radius interpreted coarse. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualCenteredCellLabelCount851 XuGap.ActualReplicaPlaquette851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F"=>RegisteredFace N.val
local notation "C"=>RegisteredFace M.val

def actualOldNativeRegisteredFineBox432(L R:ℕ)(q:C):Finset F:=by
  classical exact Finset.univ.filter (fun p=>nativeSupDist (nativeCenteredParent (m:=M.val) L p.1)
    (toNativeSite q.1)≤R)

theorem actualOldNativeFromNativeSiteInjective432 {m:ℕ}[NeZero m]:
    Function.Injective (fun x:NativeSite m=>fromNativeSite x):=by
  intro x y h
  funext j
  have hh:=congrArg (fun q:XuGap.ActualFiniteSU2OverlapU01.Site m=>((coord q j).val:ZMod m)) h
  simpa [fromNativeSiteCoord] using hh

theorem actualOldNativeRegisteredFineBoxRowCard432(L R:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(q:C):
    (actualOldNativeRegisteredFineBox432 (N:=N) L R q).card≤6*L^4*(2*R+1)^4:=by
  classical
  let S:=actualOldNativeRegisteredFineBox432 (N:=N) L R q
  let B:=actualOldNativeAffectedSiteBall432 R (toNativeSite q.1)
  let f:↥S→↥B×(Fin 4→Fin L)×HistTwo:=fun p=>
    (⟨fromNativeSite (nativeCenteredParent (m:=M.val) L p.val.1),by
      apply actualOldNativeAffectedSiteInBall432
      have hp: nativeSupDist (nativeCenteredParent (m:=M.val) L p.val.1) (toNativeSite q.1)≤R:=(Finset.mem_filter.mp p.property).2
      have hh:toNativeSite (fromNativeSite (nativeCenteredParent (m:=M.val) L p.val.1))=nativeCenteredParent (m:=M.val) L p.val.1:=by
        funext j; exact fromNativeSiteCoord _ j
      simpa only [hh] using hp⟩,nativeChildOffset L hL p.val.1,p.val.2)
  have hf:Function.Injective f:=by
    intro p q he
    apply Subtype.ext
    apply Prod.ext
    · apply nativeCenteredDigitInjective (m:=M.val) L hL hNM
      apply Prod.ext
      · exact actualOldNativeFromNativeSiteInjective432 (congrArg (fun z:↥B×(Fin 4→Fin L)×HistTwo=>z.1.val) he)
      · exact congrArg (fun z:↥B×(Fin 4→Fin L)×HistTwo=>z.2.1) he
    · exact congrArg (fun z:↥B×(Fin 4→Fin L)×HistTwo=>z.2.2) he
  have hc:=Fintype.card_le_of_injective f hf
  have hB:=actualOldNativeAffectedSiteBallCard432 R (toNativeSite q.1)
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,show Fintype.card HistTwo=6 by decide] at hc
  exact hc.trans (by
    change B.card*(L^4*6)≤_
    exact (Nat.mul_le_mul_right (L^4*6) hB).trans_eq (by ring))

theorem actualOldNativeRegisteredFineBoxColumnCard432(L R:ℕ)(p:F):
    (Finset.univ.filter (fun q:C=>p∈actualOldNativeRegisteredFineBox432 L R q)).card≤6*(2*R+1)^4:=by
  classical
  let S:=Finset.univ.filter (fun q:C=>p∈actualOldNativeRegisteredFineBox432 L R q)
  let B:=actualOldNativeAffectedSiteBall432 R (nativeCenteredParent (m:=M.val) L p.1)
  let f:↥S→↥B×HistTwo:=fun q=>
    (⟨q.val.1,by
      apply actualOldNativeAffectedSiteInBall432
      rw [actualOldNativeWeakSupSymm432]
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp q.property).2).2⟩,q.val.2)
  have hf:Function.Injective f:=by
    intro q z he
    apply Subtype.ext
    exact Prod.ext (congrArg (fun x:↥B×HistTwo=>x.1.val) he) (congrArg (fun x:↥B×HistTwo=>x.2) he)
  have hc:=Fintype.card_le_of_injective f hf
  have hB:=actualOldNativeAffectedSiteBallCard432 R (nativeCenteredParent (m:=M.val) L p.1)
  simp only [Fintype.card_coe,Fintype.card_prod,show Fintype.card HistTwo=6 by decide] at hc
  exact hc.trans (by change B.card*6≤_;exact (Nat.mul_le_mul_right 6 hB).trans_eq (by ring))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredFineBoxRowCard432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredFineBoxColumnCard432
