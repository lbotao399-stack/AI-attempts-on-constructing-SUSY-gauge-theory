import ActualExplicitStationaryMeasuredChronologyJan02
import ActualStationaryCoverLiftEmitterJan02

/-! Fresh actual stationary endpoint-lift state. The original
current source stores the full signed *periodic* tensor then
assigns one shortest endpoint lift. That loses its separate
endpoint winding fibers. This alternative reads the same
actual stationary graph source on EACH exact cover endpoint
fiber and feeds the first state into the original second
residual before the half Hessian. No additional AP sign on
periodic gauge loops; the reference→current cut ratio is
computed on the same full endpoint lift. These definitions
do not yet prove the genuine all-cover derivative summability,
the physical marked-lift (rather than periodic marked field)
source or the full quantified stationary fit. Do not replace
the old state in a fitted chronology retroactively. -/
noncomputable section
namespace Step17Source.Occupied.ActualExplicitLiftedStationaryGraphJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open Step17Source.Occupied.ActualExplicitCanonicalStationaryBankJan02
open Step17Source.Occupied.OriginalMeasuredSymmetricGraphJan02
open Step17Source.Occupied.OriginalCorrectedFieldAgreementJan02
open Step17Source.Occupied.OriginalOneSiteGeneratedBanksJan02
open Step17Source.Occupied.OriginalMaskedOneSiteBanksJan02
open Step17Source.Occupied.Marked.VariableHistory
open Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
variable {N:ℕ+}{Read:Type}

abbrev PhysicalLiftedRawDegreeRow(N:ℕ+)(k:ℕ):Type:=
  LiftVector→PhysicalRawDegreeRow N k

structure ExplicitMeasuredLiftedGraphRows(N:ℕ+) where
  cut:Paper.Lattice N
  first:PhysicalLiftedRawDegreeRow N 1
  second:PhysicalLiftedRawDegreeRow N 2

abbrev ExplicitLiftedGraphState(N:ℕ+):Type:=Option (ExplicitMeasuredLiftedGraphRows N)

/-- Original cover endpoint, NOT the shortest representative
of its periodic pair. Exactly the original based marked
gauge loops are still attached; the new endpoint label is
not an extra copy of an already folded coefficient. -/
def actualCanonicalEndpointLiftKeyJan02(k:ℕ)(i j:SpinSite N):Type:=
  Σd:{d:LiftVector//actualOccupiedPaperRouteEnd i.1 (canonicalRoute d)=j.1},
    ExplicitMarkKey k i.1

def actualExplicitLiftedCanonicalDegreeBankJan02
    (k:ℕ)(B:PhysicalLiftedRawDegreeRow N k)
    (U:Paper.GaugeField N)(r:ActualStationaryLink N→List Read)
    (referenceCut currentCut:Paper.Lattice N)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read where
  Path i j:=actualCanonicalEndpointLiftKeyJan02 k i j
  coeff i j p:=
    let route:=canonicalRoute p.1.val
    (actualOccupiedPaperAP currentCut i.1 route *
      actualOccupiedPaperAP referenceCut i.1 route) •
    ((∑colors:Fin k→Fin 3,
      (∏q:Fin k,(actualStationaryPaperCurvature
        (actualOccupiedPaperTransport U i.1 (actualMarkedLoop p.2 q)) (colors q):ℂ)) •
      (fun c e=>B p.1.val i j p.2.1 colors c e:ActualColorBlock)) *
      Paper.adjoint (actualOccupiedPaperTransport U i.1 route))
  lift i j p:=fun q=>(stride:ℤ)*p.1.val q
  reads i j p:=((actualOccupiedPaperReadList i.1 (canonicalRoute p.1.val))++
    (List.ofFn (fun q:Fin k=>actualOccupiedPaperReadList i.1 (actualMarkedLoop p.2 q))).flatten).flatMap r
  weight i j p:=Real.exp (a*stride*((canonicalRoute p.1.val).length+
    ∑q:Fin k,(actualMarkedLoop p.2 q).length))
  weight_nonneg _ _ _:=Real.exp_nonneg _

/-- Original full spatial+spin+reality orbit average, with
same exact full endpoint lift transported by actual
channel push. Reference cut seam is paid only once. -/
def actualExplicitLiftedPhysicalGraphAverageJan02
    (k:ℕ)(B:PhysicalLiftedRawDegreeRow N k)
    (U:Paper.GaugeField N)(r:ActualStationaryLink N→List Read)
    (referenceCut currentCut:Paper.Lattice N)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  let A:=fun (t:Paper.Lattice N)(h:ActualStationaryHChannel)=>
    actualStationaryGraphChannelPush h t
      (actualExplicitLiftedCanonicalDegreeBankJan02 k B
        (actualStationaryHPullField h t U) (r∘actualStationaryHPositiveRead h t)
        referenceCut (actualOldSignedPhysicalPulledCut432 h t currentCut) stride a)
  {Path i j:=Σt:Paper.Lattice N,Σh:ActualStationaryHChannel,(A t h).Path i j
   coeff i j p:=(1/((Fintype.card (Paper.Lattice N):ℂ)*
       (Fintype.card ActualStationaryHChannel:ℂ))) • (A p.1 p.2.1).coeff i j p.2.2
   lift i j p:=(A p.1 p.2.1).lift i j p.2.2
   reads i j p:=(A p.1 p.2.1).reads i j p.2.2
   weight i j p:=(A p.1 p.2.1).weight i j p.2.2
   weight_nonneg i j p:=(A p.1 p.2.1).weight_nonneg i j p.2.2}

def actualLiftedGraphBankJan02(G:ExplicitLiftedGraphState N)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N)
    (r:ActualStationaryLink N→List Read)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  match G with
  | none=>ActualCountableColorPath.zero
  | some g=>
      (actualExplicitLiftedPhysicalGraphAverageJan02 1
        (fun d=>actualRawGraphColorProjectFirstJan02 (g.first d))
        U r g.cut cut stride a).add
        (actualExplicitLiftedPhysicalGraphAverageJan02 2
          (fun d=>actualRawGraphColorProjectSecondJan02 (g.second d))
          U r g.cut cut stride a)

def actualLiftedIncomingBankJan02(G:ExplicitLiftedGraphState N)(s:ActualSmoothOccupiedStep)
    (X:Paper.GaugeField N)(cut:Paper.Lattice N)(r:ActualStationaryLink N→List Read)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  let c:Paper.Lattice N:=fun _=>(((s.L-1)/2:ℕ):ZMod N.val)
  let oldU:Paper.GaugeField N:=fun e=>X (e.1+c,e.2)
  let oldRead:ActualStationaryLink N→List Read:=fun e=>r (e.1+c,e.2)
  let old:=actualLiftedGraphBankJan02 G oldU (cut-c) oldRead 1 a
  actualOldHistoryStationaryReindex432 old (fun i=>(i.1-c,i.2))

variable {M:ℕ+}{Key I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T:ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key I)
variable (prior:ExplicitLiftedGraphState N)
local notation "C"=>T.common

/-- SAME original physical stationary X0/W0 chart, complete
zero-wave graph, with the new full endpoint-lift state
on both incoming and generated sides. -/
def actualStationaryLiftedGraphSourceJan02(out:ExplicitLiftedGraphState M)
    (B:FirstStationaryPotential M):ActualCountableColorPath (SpinSite M) (SpinSite M) Read:=
  let X0:=T.X0 B
  let W0:=T.W0 B
  let Gin:=actualLiftedIncomingBankJan02 prior C.spinStep X0 C.spinCutF C.spinReadX C.a
  let Gout:=actualLiftedGraphBankJan02 out W0 C.spinCutC C.spinReadC C.spinStep.L C.a
  actualCorrectedSymGraphExplicitJan02 C.spinHs C.spinStep X0 X0 W0
    C.spinCutF C.spinCutC C.η C.K C.a C.spinReadX C.spinReadX C.spinReadC Gin Gout 0

/-- Original path coefficient restriction BEFORE summing over
the other endpoint fibers. The coefficient is already signed
in the original cut, including the correct physical AP. The
native coarse displacement d is multiplied by the actual
original stride L because graph lifts are recorded in fine
units. No finite path cutoff is silently substituted here. -/
def actualStationaryLiftedSignedEntryJan02(out:ExplicitLiftedGraphState M)
    (B:FirstStationaryPotential M)(d:LiftVector)(i j:SpinSite M)(c e:Fin 3):ℂ:=
  let A:=actualStationaryLiftedGraphSourceJan02 T prior out B
  ∑'p:A.Path i j,if A.lift i j p=(fun q=>(C.spinStep.L:ℤ)*d q) then A.coeff i j p c e else 0

def actualMeasuredFirstLiftedJan02:PhysicalLiftedRawDegreeRow M 1:=
  fun d i j args colors c e=>
    fderiv ℝ (fun B:FirstStationaryPotential M=>
      actualStationaryLiftedSignedEntryJan02 T prior none B d i j c e)
      0 (actualPhysicalBasis (args 0,colors 0))

def actualFirstLiftedStateJan02:ExplicitLiftedGraphState M:=
  some ⟨C.spinCutC,actualMeasuredFirstLiftedJan02 T prior,fun _ _ _ _ _ _ _=>0⟩

def actualMeasuredSecondLiftedJan02:PhysicalLiftedRawDegreeRow M 2:=
  fun d i j args colors c e=>
    (1/2:ℂ)*fderiv ℝ (fun B:FirstStationaryPotential M=>
      fderiv ℝ (fun D:FirstStationaryPotential M=>
        actualStationaryLiftedSignedEntryJan02 T prior (actualFirstLiftedStateJan02 T prior) D d i j c e)
        B (actualPhysicalBasis (args 0,colors 0)))
      0 (actualPhysicalBasis (args 1,colors 1))

def actualGeneratedLiftedOutJan02:ExplicitLiftedGraphState M:=
  some ⟨C.spinCutC,actualMeasuredFirstLiftedJan02 T prior,actualMeasuredSecondLiftedJan02 T prior⟩

end Step17Source.Occupied.ActualExplicitLiftedStationaryGraphJan02
end
