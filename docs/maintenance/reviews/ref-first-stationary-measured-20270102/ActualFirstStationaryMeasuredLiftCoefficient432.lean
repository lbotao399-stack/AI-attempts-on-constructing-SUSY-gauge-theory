import ActualFirstDirectOlderUncutRows432
import ActualFirstStationaryPhysicalHav432
import ActualOccupiedCountableRootLog432
import ActualOccupiedPhysicalGraphAndLogBanks432

/-! Direct actual grouped measured Taylor source on the fixed
older-radius stationary hard jet. The original actual counted
physical endpoint group is periodized pathwise before derivative,
not a separate per-path Ward claim. Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked.OlderReferenceFirst
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open Step17Source.Occupied.Marked.StationaryHav
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
variable {N M:ℕ+}{Read:Type}
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
  (cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)
variable (tree:ActualStationaryPaperTree (N*2))(η K a:ℝ)
variable (readX:(Paper.Lattice N×Fin 4)→List Read)
variable (readC:(Paper.Lattice M×Fin 4)→List Read)
local notation "Bpot" => FirstStationaryPotential M
local notation "J0" => actualFixedDirectHardJet432 step hNM cutN cutOut tree
local notation "X0" => actualFirstStationaryX0FromHardJet432 step.L cutN J0
local notation "W0" => actualFirstStationaryW0FromOutput432 (M:=M)
local notation "fc" => actualCenteredFineCut N step.L cutN
local notation "cc" => actualCenteredCoarseCut M cutOut
local notation "rx" => (readX∘actualCenteredFineRead N step.L cutN)
local notation "ro" => (readC∘actualCenteredCoarseRead M cutOut)

def actualFirstMeasuredZeroGraph432(B:Bpot):ActualCountableColorPath (SpinSite M) (SpinSite M) Read:=
  actualFirstVariableCorrectedGraph step.L (step.J-1) step.hL (X0 B) (X0 B) (W0 B)
    fc cc η K a rx rx ro ActualCountableColorPath.zero 0

/-- The complete actual varying-H residual. G1 is the already
measured original degree-one graph evaluated at W0(B), not
a frozen H(0) approximation. -/
def actualFirstMeasuredResidualGraph432
    (G1:Bpot→ActualCountableColorPath (SpinSite M) (SpinSite M) Read)
    (B:Bpot):ActualCountableColorPath (SpinSite M) (SpinSite M) Read:=
  actualFirstVariableCorrectedGraph step.L (step.J-1) step.hL (X0 B) (X0 B) (W0 B)
    fc cc η K a rx rx ro (G1 B) 0

/-- Original finite PERIODIC measured physical endpoint
matrix. Each actual lifted path is periodized by its own AP
phase BEFORE summing, including physical winding paths.
Haar/axis extension uses actual shortest endpoint ties after
measurement, not a per-path Ward identity. -/
def actualFirstStationaryPeriodicMeasured432
    (Bank:Bpot→ActualCountableColorPath (SpinSite M) (SpinSite M) Read)
    (B:Bpot)(i j:SpinSite M)(c e:Fin 3):ℂ:=
  ∑'p:(Bank B).Path i j,
    actualOccupiedPaperAP cc i.1
      (canonicalRoute (fun μ=>(Bank B).lift i j p μ/(step.L:ℤ))) *
      (Bank B).coeff i j p c e

/-- Direct normalized shortest tie choice; this is a
particular admissible original constructor when the legacy
missing tie decoder has no independently replayed source. -/
def actualFirstMeasuredShortestWeight432 (i j:SpinSite M)(d:LiftVector):ℂ:=
  if actualOccupiedPaperRouteEnd i.1 (canonicalRoute d)=j.1 ∧
    ∀μ:Fin 4,2*(d μ).natAbs≤M.val then
    1/((2:ℂ)^((Finset.univ.filter fun μ:Fin 4=>2*(d μ).natAbs=M.val).card))
  else 0

def actualFirstStationaryArgUnit432
    (root:Paper.Lattice M)(arg:(Fin 4→ℤ)×Fin 4)(c:Fin 3):Bpot:=
  fun e=>if e.1=(actualOccupiedPaperRouteEnd root (canonicalRoute arg.1),arg.2)∧e.2=c then 1 else 0

def actualMeasuredDirectional432(f:ℝ→ℂ):ℂ:=fderiv ℝ f 0 1

def actualFirstMeasuredLiftY1_432
    (i j:SpinSite M)(d:LiftVector)(arg:(Fin 4→ℤ)×Fin 4)(c:Fin 3)(ca cb:Fin 3):ℂ:=
  let H:=actualFirstStationaryArgUnit432 i.1 arg c
  actualFirstMeasuredShortestWeight432 i j d * actualMeasuredDirectional432 (fun t=>actualFirstStationaryPeriodicMeasured432
    step cutOut (actualFirstMeasuredZeroGraph432 step hNM cutN cutOut tree η K a readX readC)
    (t•H) i j ca cb)

/-- Taylor coefficient on the two ORDERED original argument
slots (1/2 mixed derivative, both slots retained). -/
def actualFirstMeasuredLiftY2_432
    (G1:Bpot→ActualCountableColorPath (SpinSite M) (SpinSite M) Read)
    (i j:SpinSite M)(d:LiftVector)(arg:Fin 2→((Fin 4→ℤ)×Fin 4))
    (c:Fin 2→Fin 3)(ca cb:Fin 3):ℂ:=
  let H:=actualFirstStationaryArgUnit432 i.1 (arg 0) (c 0)
  let K0:=actualFirstStationaryArgUnit432 i.1 (arg 1) (c 1)
  actualFirstMeasuredShortestWeight432 i j d*(1/2:ℂ)*actualMeasuredDirectional432 (fun t=>
    actualMeasuredDirectional432 (fun u=>actualFirstStationaryPeriodicMeasured432
      step cutOut (actualFirstMeasuredResidualGraph432 step hNM cutN cutOut tree η K a readX readC G1)
      (t•H+u•K0) i j ca cb))

/-- Actual zero-wave stationary scalar contour, same X0,W0
and exact physical corrected first path bank. -/
def actualFirstStationaryMeasuredContour432(B:Bpot):ActualRootContourPathFamily (SpinCompression N M) Read:=
  actualFirstVariableCorrectedContour step.L (step.J-1) step.hL (X0 B) (X0 B) (W0 B)
    fc cc η K a rx rx ro 0

/-- Full compression root spin phase in the physical centered
MID lift, including actual coarse rooted path embedded at
L*y+c. Original contour family has same lift for all ζ. -/
def actualFirstCompressionPeriodicPhase432
    (C:ActualRootContourPathFamily (SpinCompression N M) Read)
    (i:SpinCompression N M)(p:(C.bank 0).Path i i):ℂ:=
  let x:Paper.Lattice N:=match i with
    | .inl f=>f.val.1
    | .inr g=>actualSmoothRoot step.L g.val.1
  actualOccupiedPaperAP fc x (canonicalRoute ((C.bank 0).lift i i p))

/-- Exact original positive rooted log,
at a centered OUTPUT root. Sum all true compressed spin
roots whose actual parent is here. No global trace cyclicity,
no extra 12/18 spin/color factor. Internal winding AP is explicitly removed
to fit PERIODIC spin, not restored as an open spin end. -/
def actualFirstMeasuredRootLog432(B:Bpot)(lo hi:ℝ)(root:Paper.Lattice M):ℂ:=
  let C:=actualFirstStationaryMeasuredContour432 step hNM cutN cutOut tree η K a readX readC B
  ∑i:SpinCompression N M,
    if actualCompressionRootParent step.L i=root then
      ∑'p:(C.bank 0).Path i i,actualFirstCompressionPeriodicPhase432 step cutN C i p *
        actualRootLogPathCoeff C lo hi i p
    else 0

def actualFirstMeasuredLiftR2_432(lo hi:ℝ)(root:Paper.Lattice M)
    (arg:Fin 2→((Fin 4→ℤ)×Fin 4))(c:Fin 2→Fin 3):ℂ:=
  let H:=actualFirstStationaryArgUnit432 root (arg 0) (c 0)
  let K0:=actualFirstStationaryArgUnit432 root (arg 1) (c 1)
  -(1/2:ℂ)*actualMeasuredDirectional432 (fun t=>
    actualMeasuredDirectional432 (fun u=>actualFirstMeasuredRootLog432 step hNM cutN cutOut
      tree η K a readX readC (t•H+u•K0) lo hi root))

end Step17Source.Occupied.Marked.OlderReferenceFirst
