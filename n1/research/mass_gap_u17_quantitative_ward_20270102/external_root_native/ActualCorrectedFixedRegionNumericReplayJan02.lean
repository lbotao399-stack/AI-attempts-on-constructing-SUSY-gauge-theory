import ActualExplicitRegionalFiniteReadsJan02
import ActualCorrectedNumberDuhamelReadEqJan02

/-! Numerical (not only read/raw) replay of the actual same-class
fixed newest/older sign and graph coefficient. Two chart values
share the original master keep, actual regionOf and prior.
Native replay pending. -/
namespace Step17Source.Occupied.ExplicitCorrectedFixedSymmetricRegionJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {N M:ℕ+}{Read Key I Chart:Type}{q:ℕ}
  [Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "FS"=>Slot N.val
variable [LinearOrder FS]
variable (T:ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key I)
variable (prior:ExplicitGraphState N)
local notation "C"=>T.common
variable (Fσ Vstar:Chart→Paper.GaugeField N)(base z w:Chart)
variable (regionOf:ActualMidStoredLink432 N→Option (Fin q))
variable (readF readVs query:(Paper.Lattice N×Fin 4)→List Read)
variable {agree:Read→Prop}
variable (hF:∀e,(∀b∈readF e,agree b)→Fσ z e=Fσ w e)
variable (hV:∀e,(∀b∈readVs e,agree b)→Vstar z e=Vstar w e)
local notation "U" x stage=>actualHybridMidField432 (Fσ x) (Vstar x) regionOf stage
local notation "r" stage=>actualOldHybridSignReadMap432 readF readVs query regionOf stage
local notation "f"=>actualCenteredFineCut N C.spinStep.L C.cutF
local notation "SIGN" x stage=>
  actualOldHistorySymLiteralCumulativeHybridSignBank432 C.spinHs C.spinStep C.cutF
    (Fσ x) (Vstar x) regionOf stage readF readVs query C.η C.K C.a
local notation "GRAPH" x stage=>explicitHybridGraph T prior Fσ Vstar regionOf readF readVs query x stage
local notation "sIso" x y stage older=>
  actualOldHistorySymLiteralCumulativeSignIso432 C.spinHs (U x stage) (U y older)
    f C.η C.K C.a (r stage) (r older) 1
local notation "gIso" x y stage older=>
  explicitHybridGraphIso T prior Fσ Vstar regionOf readF readVs query x y stage older

/-- Actual same fixed hybrid read branch, not a global assertion
that Fsigma and Vstar coincide. True selected read list plus the
immutable query is preserved at the same region stage. -/
theorem actualFixedHybridNumericReadJan02 (stage:ℕ)(e:Paper.Lattice N×Fin 4)
    (h:∀b∈(r stage) e,agree b):
    U z stage e=U w stage e:=by
  unfold actualOldHybridSignReadMap432 at h
  unfold actualHybridMidField432
  cases he:regionOf e with
  | none=>
    simp only [he] at h ⊢
    exact hF e (fun b hb=>h b (by simp [hb]))
  | some i=>
    by_cases hi:i.val<stage
    · simp only [he,hi,if_true] at h ⊢
      exact hV e (fun b hb=>h b (by simp [hb]))
    · simp only [he,hi,if_false] at h ⊢
      exact hF e (fun b hb=>h b (by simp [hb]))

/-- Both path labels derive from one common source label via
actual BetweenIso. Use the four-corner square plus a self-chart
numeric agreement, rather than claiming the self map definally
refl on a variable power. Only actual z-side reads are required. -/
theorem actualRegionSignCommonBaseCoeffJan02(stage:ℕ)(i j:SpinSite N)
    (p:(SIGN base stage).Path i j)
    (hr:∀b∈(SIGN z stage).reads i j ((sIso base z stage stage).shape i j p),agree b):
    (SIGN z stage).coeff i j ((sIso base z stage stage).shape i j p)=
      (SIGN w stage).coeff i j ((sIso base w stage stage).shape i j p):=by
  let R:=actualExplicitRegionalSignReadJan02 C.spinHs f C.η C.K C.a 1
    (U z stage) (U w stage) (r stage) (actualFixedHybridNumericReadJan02
      Fσ Vstar z w regionOf readF readVs query hF hV stage)
  let Rw:=actualExplicitRegionalSignReadJan02 C.spinHs f C.η C.K C.a 1
    (U w stage) (U w stage) (r stage) (agree:=fun _=>True) (fun _ _=>rfl)
  have hR:=R.coefficient i j ((sIso base z stage stage).shape i j p) hr
  have hRw:=Rw.coefficient i j ((sIso base w stage stage).shape i j p) (fun _ _=>trivial)
  change _=(SIGN w stage).coeff i j (R.liftIso.shape i j _) at hR
  change _=(SIGN w stage).coeff i j (Rw.liftIso.shape i j _) at hRw
  rw [actualExplicitRegionalSignReadShapeJan02] at hR hRw
  have hs:=actualExplicitCumulativeSignRegionalSquareJan02 C.spinHs
    (U base stage) (U z stage) (U w stage) (U w stage) f C.η C.K C.a
    (r stage) (r stage) (r stage) (r stage) 1 i j p
  rw [←hs] at hR
  exact hR.trans hRw.symm

theorem actualRegionGraphCommonBaseCoeffJan02(stage:ℕ)(i j:SpinSite N)
    (p:(GRAPH base stage).Path i j)
    (hr:∀b∈(GRAPH z stage).reads i j ((gIso base z stage stage).shape i j p),agree b):
    (GRAPH z stage).coeff i j ((gIso base z stage stage).shape i j p)=
      (GRAPH w stage).coeff i j ((gIso base w stage stage).shape i j p):=by
  let R:=actualExplicitRegionalGraphReadJan02 C.spinHs f C.η C.K C.a 1 prior C.spinStep
    (U z stage) (U w stage) (r stage) (actualFixedHybridNumericReadJan02
      Fσ Vstar z w regionOf readF readVs query hF hV stage)
  let Rw:=actualExplicitRegionalGraphReadJan02 C.spinHs f C.η C.K C.a 1 prior C.spinStep
    (U w stage) (U w stage) (r stage) (agree:=fun _=>True) (fun _ _=>rfl)
  have hR:=R.coefficient i j ((gIso base z stage stage).shape i j p) hr
  have hRw:=Rw.coefficient i j ((gIso base w stage stage).shape i j p) (fun _ _=>trivial)
  change _=(GRAPH w stage).coeff i j (R.liftIso.shape i j _) at hR
  change _=(GRAPH w stage).coeff i j (Rw.liftIso.shape i j _) at hRw
  rw [actualExplicitRegionalGraphReadIsoJan02] at hR hRw
  have hs:=actualExplicitGraphRegionalSquareJan02 C.spinHs
    (U base stage) (U z stage) (U w stage) (U w stage) f C.η C.K C.a
    (r stage) (r stage) (r stage) (r stage) 1 prior C.spinStep i j p
  rw [←hs] at hR
  exact hR.trans hRw.symm

variable (j:Fin q)
local notation "k"=>j.val+1
local notation "slot"=>actualOldCenteredFineSlotEquiv432 N C.spinStep.L C.cutF
local notation "sAnchor" x i l=>((sIso base base k k).shape i l).symm.trans ((sIso base x k k).shape i l)
local notation "gAnchor" x i l=>((gIso base base k k).shape i l).symm.trans ((gIso base x k k).shape i l)
variable (keepS:∀i l,Finset ((SIGN base k).Path i l))
variable (keepG:∀i l,Finset ((GRAPH base k).Path i l))
local notation "S1" x=>fixedNewestSign T Fσ Vstar base regionOf readF readVs query j keepS x
local notation "S0" x=>fixedOlderSign T Fσ Vstar base regionOf readF readVs query j keepS x
local notation "G1" x=>fixedNewestGraph T prior Fσ Vstar base regionOf readF readVs query j keepG x
local notation "G0" x=>fixedOlderGraph T prior Fσ Vstar base regionOf readF readVs query j keepG x

variable (hFn:∀e,readF e≠[])(hVn:∀e,readVs e≠[])

/-- Original resolved physical base label type, newest numeric
coefficient, and complete read/probability factor retained. -/
def actualFixedNewestSignNumericReadJan02:
    ActualFinitePathReadAgreement432 (S1 z).reads (S1 w).reads agree where
  shape _ _:=Equiv.refl _
  reads i l p:=(actualFixedNewestSignReadsJan02 T Fσ Vstar base regionOf readF readVs query j
    hFn hVn keepS z i l p).trans
    (actualFixedNewestSignReadsJan02 T Fσ Vstar base regionOf readF readVs query j
      hFn hVn keepS w i l p).symm
  weight i l p:=rfl
  coeff i l p hp:=by
    let t:=((sIso base base k k).shape (slot i).1 (slot l).1).symm p.val
    exact congrArg (fun B=>B (slot i).2 (slot l).2)
      (actualRegionSignCommonBaseCoeffJan02 T Fσ Vstar base z w regionOf readF readVs query
        hF hV k (slot i).1 (slot l).1 t hp)

def actualFixedNewestGraphNumericReadJan02:
    ActualFinitePathReadAgreement432 (G1 z).reads (G1 w).reads agree where
  shape _ _:=Equiv.refl _
  reads i l p:=(actualFixedNewestGraphReadsJan02 T prior Fσ Vstar base regionOf readF readVs query j
    hFn hVn keepG z i l p).trans
    (actualFixedNewestGraphReadsJan02 T prior Fσ Vstar base regionOf readF readVs query j
      hFn hVn keepG w i l p).symm
  weight i l p:=rfl
  coeff i l p hp:=by
    let t:=((gIso base base k k).shape (slot i).1 (slot l).1).symm p.val
    exact congrArg (fun B=>B (slot i).2 (slot l).2)
      (actualRegionGraphCommonBaseCoeffJan02 T prior Fσ Vstar base z w regionOf readF readVs query
        hF hV k (slot i).1 (slot l).1 t hp)

def actualFixedOlderSignNumericReadJan02:
    ActualFinitePathReadAgreement432 (S0 z).reads (S0 w).reads agree where
  shape _ _:=Equiv.refl _
  reads i l p:=(actualFixedOlderSignReadsJan02 T Fσ Vstar base regionOf readF readVs query j
    hFn hVn keepS z i l p).trans
    (actualFixedOlderSignReadsJan02 T Fσ Vstar base regionOf readF readVs query j
      hFn hVn keepS w i l p).symm
  weight i l p:=rfl
  coeff i l p hp:=by
    let i0:=(slot i).1
    let l0:=(slot l).1
    let t:=((sIso base base k k).shape i0 l0).symm p.val
    let t0:=(sIso base base k j.val).shape i0 l0 t
    have hz:=actualExplicitCumulativeSignRegionalSquareJan02 C.spinHs
      (U base k) (U z k) (U base j.val) (U z j.val) f C.η C.K C.a
      (r k) (r k) (r j.val) (r j.val) 1 i0 l0 t
    have hw:=actualExplicitCumulativeSignRegionalSquareJan02 C.spinHs
      (U base k) (U w k) (U base j.val) (U w j.val) f C.η C.K C.a
      (r k) (r k) (r j.val) (r j.val) 1 i0 l0 t
    change ∀b∈(SIGN z j.val).reads i0 l0
      ((sIso z z k j.val).shape i0 l0 ((sIso base z k k).shape i0 l0 t)),agree b at hp
    rw [←hz] at hp
    have he:=actualRegionSignCommonBaseCoeffJan02 T Fσ Vstar base z w regionOf readF readVs query
      hF hV j.val i0 l0 t0 hp
    change (SIGN z j.val).coeff i0 l0 _ (slot i).2 (slot l).2=
      (SIGN w j.val).coeff i0 l0 _ (slot i).2 (slot l).2
    rw [←hz,←hw]
    exact congrArg (fun B=>B (slot i).2 (slot l).2) he

def actualFixedOlderGraphNumericReadJan02:
    ActualFinitePathReadAgreement432 (G0 z).reads (G0 w).reads agree where
  shape _ _:=Equiv.refl _
  reads i l p:=(actualFixedOlderGraphReadsJan02 T prior Fσ Vstar base regionOf readF readVs query j
    hFn hVn keepG z i l p).trans
    (actualFixedOlderGraphReadsJan02 T prior Fσ Vstar base regionOf readF readVs query j
      hFn hVn keepG w i l p).symm
  weight i l p:=rfl
  coeff i l p hp:=by
    let i0:=(slot i).1
    let l0:=(slot l).1
    let t:=((gIso base base k k).shape i0 l0).symm p.val
    let t0:=(gIso base base k j.val).shape i0 l0 t
    have hz:=actualExplicitGraphRegionalSquareJan02 C.spinHs
      (U base k) (U z k) (U base j.val) (U z j.val) f C.η C.K C.a
      (r k) (r k) (r j.val) (r j.val) 1 prior C.spinStep i0 l0 t
    have hw:=actualExplicitGraphRegionalSquareJan02 C.spinHs
      (U base k) (U w k) (U base j.val) (U w j.val) f C.η C.K C.a
      (r k) (r k) (r j.val) (r j.val) 1 prior C.spinStep i0 l0 t
    change ∀b∈(GRAPH z j.val).reads i0 l0
      ((gIso z z k j.val).shape i0 l0 ((gIso base z k k).shape i0 l0 t)),agree b at hp
    rw [←hz] at hp
    have he:=actualRegionGraphCommonBaseCoeffJan02 T prior Fσ Vstar base z w regionOf readF readVs query
      hF hV j.val i0 l0 t0 hp
    change (GRAPH z j.val).coeff i0 l0 _ (slot i).2 (slot l).2=
      (GRAPH w j.val).coeff i0 l0 _ (slot i).2 (slot l).2
    rw [←hz,←hw]
    exact congrArg (fun B=>B (slot i).2 (slot l).2) he

end
end Step17Source.Occupied.ExplicitCorrectedFixedSymmetricRegionJan02
