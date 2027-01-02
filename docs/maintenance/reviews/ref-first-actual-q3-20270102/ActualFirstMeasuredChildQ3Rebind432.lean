import ActualFirstFixedNativeQ3Evaluator432
import ActualFirstUncutStationaryFromProtectedTable432
import ActualFirstUncutStationaryChildQuartic432

/-! Actual measured per-bond third physical jet and explicit first
child cubic/quartic finite-mesh residual. Source candidate pending
original import closure and the copied/native type bridge; the
physical Q3 equality is the companion complete-pair proof. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix
open Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩

/-- Native physical cochain has coordinate pair (link,color);
the isolated strict core evaluates the same data in color-first
order. No offset or physical sign is inserted here. -/
def actualFirstNativeColorJetInput432(A:ActualFrameInput N.val):
    ActualFirstExactQ2Core432.ColorCochain N.val:=
  fun c e=>A(e,c)

variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
variable (cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)(Ucopy:Paper.GaugeField(N*2))
variable (T:ActualFirstProtectedReferenceTable432 N M (I:=I) step hNM cutN (cutN+1) Ucopy)

/-- Same measured bond's third MID log input, same centered signed
physical map as actualFirstTableStationaryMid1/Mid2. -/
def actualFirstTableStationaryMid3_432(h:ActualOrdinaryStationaryChannel)
    (A:FirstStationaryPotential(N*2)):ActualFrameInput N.val:=
  let ctr:Paper.Lattice N:=fun _=>(((step.L-1)/2:ℕ):ZMod N.val)
  actualOrdinaryNativeStationaryPotential step.L cutN
    (actualOrdinarySignedPotential ctr h (actualFirstHardMid3_432 step.L cutN A))

/-- Direct all-degree physical predictor of the same exact record:
use actualOrderedFrameTable on its full -1 lifts and chosen
preliminary orders; its actual J-fold member/axis/root remain. -/
def actualFirstRecordPhysicalQJet3_432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) step.L step.J)
    (A B C:ActualFrameInput N.val):ActualFirstExactQ2Core432.PhysicalLieJet3:=
  let WL:=actualOrderedFrameTable D.rootL D.lift D.σL
  let WR:=actualOrderedFrameTable D.rootR D.lift D.σR
  let PL:ActualFirstExactQ2Core432.FrameRoutes N.val I FrameOrder:=
    ⟨WL.site,WL.pair,WL.weight⟩
  let PR:ActualFirstExactQ2Core432.FrameRoutes N.val I FrameOrder:=
    ⟨WR.site,WR.pair,WR.weight⟩
  let a:=actualFirstNativeColorJetInput432 A
  let b:=actualFirstNativeColorJetInput432 B
  let c:=actualFirstNativeColorJetInput432 C
  let ell:=fun d:ActualFirstExactQ2Core432.OffsetChoice step.L step.J=>
    let x:=D.member d
    ActualFirstExactQ2Core432.jetBCH
      (ActualFirstExactQ2Core432.jetBCH
        (ActualFirstExactQ2Core432.physicalRootJet3 PL a b c D.r0 x)
        (ActualFirstExactQ2Core432.physicalPathJet3 a b c (PL.site x)
          (List.replicate step.L (.inl D.axis))))
      (ActualFirstExactQ2Core432.jetNeg
        (ActualFirstExactQ2Core432.physicalRootJet3 PR a b c D.r0 x))
  ActualFirstExactQ2Core432.physicalNormalizeMeanJet3 ell
    (fun _=>1/(step.L:ℝ)^(4*step.J))

def actualFirstTableStationaryQJet3_432(h:ActualOrdinaryStationaryChannel)
    (A:FirstStationaryPotential(N*2))(e:ActualStationaryLink M):
    ActualFirstExactQ2Core432.PhysicalLieJet3:=
  let D:=T.data h (actualFirstStationaryNativeBond432 cutOut e)
  actualFirstRecordPhysicalQJet3_432 step D
    (actualFirstTableStationaryMid1_432 step cutN h A)
    (actualFirstTableStationaryMid2_432 step cutN h A)
    (actualFirstTableStationaryMid3_432 step cutN h A)

/-- The original E3 uses SINE of the whole relative group, not
the predictor log third alone. -/
def actualFirstTableUncutE3_432(A:FirstStationaryPotential(N*2))
    (B:FirstStationaryPotential M):ActualFirstUncutStationaryRow432 N M→ℝ
  | .inl p=>actualOrdinaryStationaryF3_432 A p
  | .inr p=>
    let Bh:=actualOrdinarySignedPotential 0 p.1 B
    let Qj:=actualFirstTableStationaryQJet3_432 step hNM cutN cutOut Ucopy T p.1 A p.2.1
    actualOrdinaryStationaryChannelScale*Real.sqrt step.κ*
      ActualFirstExactQ2Core432.physicalNoiseSineThird
        (fun c=>Bh (p.2.1,c)) Qj p.2.2

def actualFirstTableUncutChordQuartic432(A:FirstStationaryPotential(N*2))
    (B:FirstStationaryPotential M):ℝ:=
  (1/8:ℝ)*(∑ p:Paper.Lattice(N*2)×HistTwo,
    (∑ c:Fin 3,actualOrdinaryStationaryF1 A (p.1,p.2,c)^2)^2)+
  (step.κ/8)*(∑ h:ActualOrdinaryStationaryChannel,
    let Bh:=actualOrdinarySignedPotential 0 h B
    let Q1:=actualFirstTableStationaryQ1_432 step hNM cutN cutOut Ucopy T h A
    ∑ p:ActualStationaryLink M,(∑ c:Fin 3,(Bh (p,c)-Q1 (p,c))^2)^2)/
      (Fintype.card ActualOrdinaryStationaryChannel:ℝ)

def actualFirstTableUncutCubic432(A:FirstStationaryPotential(N*2))
    (B:FirstStationaryPotential M):ℝ:=
  let E1:=actualFirstTableUncutE1_432 step hNM cutN cutOut Ucopy T A B
  let E2:=actualFirstTableUncutE2_432 step hNM cutN cutOut Ucopy T A B
  ∑i:ActualFirstUncutStationaryRow432 N M,E1 i*E2 i

def actualFirstTableUncutQuartic432(A:FirstStationaryPotential(N*2))
    (B:FirstStationaryPotential M):ℝ:=
  let E1:=actualFirstTableUncutE1_432 step hNM cutN cutOut Ucopy T A B
  let E2:=actualFirstTableUncutE2_432 step hNM cutN cutOut Ucopy T A B
  let E3:=actualFirstTableUncutE3_432 step hNM cutN cutOut Ucopy T A B
  (∑i:ActualFirstUncutStationaryRow432 N M,E1 i*E3 i+(1/2:ℝ)*(E2 i)^2)+
    actualFirstTableUncutChordQuartic432 step hNM cutN cutOut Ucopy T A B

variable (tree:ActualStationaryPaperTree(N*2))
variable (row:ActualOrdinaryRowConstants)

/-- Actual finite stationary child residual, using same actual
fixed uncut measured full tree, with both B-dependent terms
retained. Outgoing base is actual hard2 then one soft step. -/
def actualFirstTableChildCubicResidual432(B:FirstStationaryPotential M):ℝ:=
  let A:=actualFirstTableUncutAlinear432 step hNM cutN cutOut Ucopy T tree B
  actualFirstTableUncutCubic432 step hNM cutN cutOut Ucopy T A B-
    actualOrdinaryOutputBaseCubic432 [] step row B

def actualFirstTableChildQuarticResidual432 {Key:Type}
    (new3:Key→ActualOrdinaryClassicalC3Record M)(B:FirstStationaryPotential M):ℝ:=
  let A:=actualFirstTableUncutAlinear432 step hNM cutN cutOut Ucopy T tree B
  let force:=actualFirstTableUncutForce2_432 step hNM cutN cutOut Ucopy T tree A B
  let H:=actualFirstTableUncutHtree432 step hNM cutN cutOut Ucopy T tree
  actualFirstTableUncutQuartic432 step hNM cutN cutOut Ucopy T A B-
    (1/2:ℝ)*(∑j:actualOrdinaryStationaryActive tree,force j*(H⁻¹ *ᵥ force) j)-
    actualOrdinaryOutputBaseQuartic432 [] step row B-
    actualOrdinaryClassicalC3QuarticComplete432 new3 B

/-- Complete finite polarized coefficient methods; the universal
cover limit and original coupled Laurent lift remain separate. -/
def actualFirstTableChildCubicPolarized432(B:Fin 3→FirstStationaryPotential M):ℝ:=
  let R:=actualFirstTableChildCubicResidual432 step hNM cutN cutOut Ucopy T tree row
  (∑K:Finset(Fin 3),(-1:ℝ)^(3-K.card)*R (∑j∈K,B j))/6

def actualFirstTableChildQuarticPolarized432 {Key:Type}
    (new3:Key→ActualOrdinaryClassicalC3Record M)(B:Fin 4→FirstStationaryPotential M):ℝ:=
  let R:=actualFirstTableChildQuarticResidual432 step hNM cutN cutOut Ucopy T tree row new3
  (∑K:Finset(Fin 4),(-1:ℝ)^(4-K.card)*R (∑j∈K,B j))/24

end Step17Source.Occupied.Marked
