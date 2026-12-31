import ActualOldVariableSmoothColumnPhysicalLiveCard432
import ActualOrdinaryCumulativeSameXBank432

/-! Physical live-label fiber for the actual OLD cumulative
free particle/hole end Fourier paths. At fixed fine endpoint
and lift d, one coarse physical site, four spin choices.
At fixed coarse endpoint and d, inject into the true fine
residue-spin cell. No collapse of winding labels. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable {N M : ℕ+}
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
variable (L : ℕ) (hL : 0<L) (hn : N.val=L*M.val)
local instance : NeZero L := ⟨hL.ne'⟩

abbrev ActualOldFreeParticleFineLive432 (x : SpinSite N) (d : LiftVector) :=
  {y : SpinSite M //
    actualOccupiedPaperRouteEnd (actualSmoothRoot L y.1)
      (canonicalRoute (actualFreeEndLift L hL x d true))=x.1}

abbrev ActualOldFreeHoleFineLive432 (x : SpinSite N) (d : LiftVector) :=
  {y : SpinSite M //
    actualOccupiedPaperRouteEnd x.1
      (canonicalRoute (actualFreeEndLift L hL x d false))=
      actualSmoothRoot L y.1}

theorem actualOldFreeParticleFineSpinInj432 (x : SpinSite N) (d : LiftVector) :
    Function.Injective (fun y : ActualOldFreeParticleFineLive432 (M:=M) L hL x d =>
      y.val.2) := by
  intro y z he
  have hroot : actualSmoothRoot (N:=N) L y.val.1=
      actualSmoothRoot L z.val.1:=by
    funext i
    have hy:=congrFun y.property i
    have hz:=congrFun z.property i
    rw [actualOldPaperRouteNet432,canonicalRoute_net] at hy hz
    exact add_right_cancel (hy.trans hz.symm)
  exact Subtype.ext (Prod.ext (actualOldSmoothRootInjective432 L hn hroot) he)

theorem actualOldFreeHoleFineSpinInj432 (x : SpinSite N) (d : LiftVector) :
    Function.Injective (fun y : ActualOldFreeHoleFineLive432 (M:=M) L hL x d =>
      y.val.2) := by
  intro y z he
  have hroot : actualSmoothRoot (N:=N) L y.val.1=
      actualSmoothRoot L z.val.1:=y.property.symm.trans z.property
  exact Subtype.ext (Prod.ext (actualOldSmoothRootInjective432 L hn hroot) he)

theorem actualOldFreeParticleFineLiveCard432 (x : SpinSite N) (d : LiftVector) :
    Fintype.card (ActualOldFreeParticleFineLive432 (M:=M) L hL x d)≤4:=by
  classical
  simpa using Fintype.card_le_of_injective _
    (actualOldFreeParticleFineSpinInj432 L hL hn x d)

theorem actualOldFreeHoleFineLiveCard432 (x : SpinSite N) (d : LiftVector) :
    Fintype.card (ActualOldFreeHoleFineLive432 (M:=M) L hL x d)≤4:=by
  classical
  simpa using Fintype.card_le_of_injective _
    (actualOldFreeHoleFineSpinInj432 L hL hn x d)

abbrev ActualOldFreeParticleCoarseLive432 (y : SpinSite M) (d : LiftVector) :=
  {x : SpinSite N //
    actualOccupiedPaperRouteEnd (actualSmoothRoot L y.1)
      (canonicalRoute (actualFreeEndLift L hL x d true))=x.1}

abbrev ActualOldFreeHoleCoarseLive432 (y : SpinSite M) (d : LiftVector) :=
  {x : SpinSite N //
    actualOccupiedPaperRouteEnd x.1
      (canonicalRoute (actualFreeEndLift L hL x d false))=
      actualSmoothRoot L y.1}

theorem actualOldFreeParticleCoarseResidueInj432 (y : SpinSite M) (d : LiftVector) :
    Function.Injective (fun x : ActualOldFreeParticleCoarseLive432 (N:=N) L hL y d =>
      actualFineCellIndex L hL x.val) := by
  intro x z he
  have hl : actualFreeEndLift L hL x.val d true =
      actualFreeEndLift L hL z.val d true:=by unfold actualFreeEndLift;rw [he]
  have hsite : x.val.1=z.val.1:=by rw [←x.property,←z.property,hl]
  exact Subtype.ext (Prod.ext hsite (congrArg Prod.snd he))

theorem actualOldFreeHoleCoarseResidueInj432 (y : SpinSite M) (d : LiftVector) :
    Function.Injective (fun x : ActualOldFreeHoleCoarseLive432 (N:=N) L hL y d =>
      actualFineCellIndex L hL x.val) := by
  intro x z he
  have hl : actualFreeEndLift L hL x.val d false =
      actualFreeEndLift L hL z.val d false:=by unfold actualFreeEndLift;rw [he]
  have hsite : x.val.1=z.val.1:=by
    funext i
    have hx:=congrFun x.property i
    have hz:=congrFun z.property i
    rw [actualOldPaperRouteNet432,canonicalRoute_net,hl] at hx
    rw [actualOldPaperRouteNet432,canonicalRoute_net] at hz
    exact add_right_cancel (hx.trans hz.symm)
  exact Subtype.ext (Prod.ext hsite (congrArg Prod.snd he))

theorem actualOldFreeParticleCoarseLiveCard432 (y : SpinSite M) (d : LiftVector) :
    Fintype.card (ActualOldFreeParticleCoarseLive432 (N:=N) L hL y d)≤4*L^4:=by
  classical
  have h:=Fintype.card_le_of_injective _
    (actualOldFreeParticleCoarseResidueInj432 (N:=N) L hL y d)
  simpa [ActualCellSpin,Fintype.card_prod,Fintype.card_fun,mul_comm] using h

theorem actualOldFreeHoleCoarseLiveCard432 (y : SpinSite M) (d : LiftVector) :
    Fintype.card (ActualOldFreeHoleCoarseLive432 (N:=N) L hL y d)≤4*L^4:=by
  classical
  have h:=Fintype.card_le_of_injective _
    (actualOldFreeHoleCoarseResidueInj432 (N:=N) L hL y d)
  simpa [ActualCellSpin,Fintype.card_prod,Fintype.card_fun,mul_comm] using h

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldFreeParticleFineLiveCard432
#print axioms Step17Source.Occupied.Marked.actualOldFreeHoleCoarseLiveCard432
