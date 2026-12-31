import ActualOrdinaryStationaryFullPhysicalJet432
import ActualFirstStationaryMeasuredChain432

/-! Exact full uncut FIRST classical stationary signed jet, on the
true physical hard fine tree slice. The top canonical C3 is not
zero: its complete signed homogeneous match to Wilson−base
(Lemma16.1 (16.4)) permits using literal Wilson through degree3
for this stationary measurement ONLY. Actual stored C3 path keys
remain separate in the physical component expansion. No truncated
ell/H inverse or ordinary prior gauge metric is inserted here. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open scoped BigOperators Matrix
open Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

/-- The literal Paper.fineSite is 2*x+1. The actual centered
coordinate is translated before the hard two-link read, not after
choosing some independent MID coefficients. -/
def actualFirstHardMid1_432 (L:ℕ)(cutF:Paper.Lattice N)
    (A:FirstStationaryPotential (N*2)):FirstStationaryPotential N:=
  fun e=>let x:=Paper.fineSite (e.1.1+actualCenteredFineShift N L cutF)
    A ((x,e.1.2),e.2)+A ((x+Paper.unitStep e.1.2,e.1.2),e.2)

def actualFirstHardMid2_432 (L:ℕ)(cutF:Paper.Lattice N)
    (A:FirstStationaryPotential (N*2)):FirstStationaryPotential N:=
  fun e=>let x:=Paper.fineSite (e.1.1+actualCenteredFineShift N L cutF)
    (1/2:ℝ)*actualOrdinaryColorBracket
      (fun c=>A ((x,e.1.2),c))
      (fun c=>A ((x+Paper.unitStep e.1.2,e.1.2),c)) e.2

/-- Actual soft predictor on the hard product: linear response to
the hard degree2 term PLUS actual intrinsic soft degree2 response.
Every signed channel uses the same actual raw hard input and the
literal corresponding centered orientation. -/
def actualFirstHardSoftQ1_432 (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(h:ActualOrdinaryStationaryChannel)
    (A:FirstStationaryPotential (N*2)):FirstStationaryPotential M:=
  let ctr:Paper.Lattice N:=fun _=>(((step.L-1)/2:ℕ):ZMod N.val)
  actualOrdinaryStationaryQ1 step data cutF
    (actualOrdinarySignedPotential ctr h (actualFirstHardMid1_432 step.L cutF A))

def actualFirstHardSoftQ2_432 (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(h:ActualOrdinaryStationaryChannel)
    (A:FirstStationaryPotential (N*2)):FirstStationaryPotential M:=
  let ctr:Paper.Lattice N:=fun _=>(((step.L-1)/2:ℕ):ZMod N.val)
  let V1:=actualOrdinarySignedPotential ctr h (actualFirstHardMid1_432 step.L cutF A)
  let V2:=actualOrdinarySignedPotential ctr h (actualFirstHardMid2_432 step.L cutF A)
  actualOrdinaryStationaryQ1 step data cutF V2+actualOrdinaryStationaryQ2 step data cutF V1

/-- Full unit first action's signed jets. The true top fine Wilson
sum is invariant under every signed orientation, so appears ONCE.
The soft noise retains the actual normalized orientation average.
An outgoing-only action is B-only, hence irrelevant to active force. -/
abbrev ActualFirstUncutStationaryRow432 (N M:ℕ+):=
  (Paper.Lattice (N*2)×HistTwo×Fin 3)⊕
    (ActualOrdinaryStationaryChannel×(Paper.Lattice M×Fin 4)×Fin 3)

def actualFirstUncutE1_432 (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(A:FirstStationaryPotential (N*2))
    (B:FirstStationaryPotential M):ActualFirstUncutStationaryRow432 N M→ℝ
  | .inl p=>actualOrdinaryStationaryF1 A p
  | .inr p=>
    let B0:=actualOrdinarySignedPotential 0 p.1 B
    actualOrdinaryStationaryChannelScale*Real.sqrt step.κ*
      (B0 p.2-actualFirstHardSoftQ1_432 step data cutF p.1 A p.2)

def actualFirstUncutE2_432 (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(A:FirstStationaryPotential (N*2))
    (B:FirstStationaryPotential M):ActualFirstUncutStationaryRow432 N M→ℝ
  | .inl p=>actualOrdinaryStationaryF2 A p
  | .inr p=>
    let B0:=actualOrdinarySignedPotential 0 p.1 B
    let Q1:=actualFirstHardSoftQ1_432 step data cutF p.1 A
    let Q2:=actualFirstHardSoftQ2_432 step data cutF p.1 A
    actualOrdinaryStationaryChannelScale*Real.sqrt step.κ*
      (-Q2 p.2-(1/2:ℝ)*actualOrdinaryColorBracket
        (fun c=>B0 (p.2.1,c)) (fun c=>Q1 (p.2.1,c)) p.2.2)

/-- Physical homogeneous degree2 and degree3 polynomials of the
full uncut first action, modulo a B-only scalar. Equality to the
actual signed original coefficient (Wilson matching/true predictor
branch) is the named analytic source, not obtained just by naming
these finite polynomials. -/
def actualFirstUncutS2_432 (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(A:FirstStationaryPotential (N*2))
    (B:FirstStationaryPotential M):ℝ:=
  (1/2:ℝ)*∑i,(actualFirstUncutE1_432 step data cutF A B i)^2

def actualFirstUncutS3_432 (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(A:FirstStationaryPotential (N*2))
    (B:FirstStationaryPotential M):ℝ:=
  ∑i,actualFirstUncutE1_432 step data cutF A B i*actualFirstUncutE2_432 step data cutF A B i

/-- True hard FINE stationary tree, not an auxiliary MID forest
and not a cut window covariance. Its actual root/link roster is
supplied by the original first compound tree-slice producer. -/
def actualFirstUncutLtree432 (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(T:ActualStationaryPaperTree (N*2)):
    Matrix (ActualFirstUncutStationaryRow432 N M) (actualOrdinaryStationaryActive T) ℝ:=
  fun i j=>actualFirstUncutE1_432 step data cutF
    (actualOrdinaryStationaryActiveUnit T j) 0 i

def actualFirstUncutHtree432 (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(T:ActualStationaryPaperTree (N*2)):
    Matrix (actualOrdinaryStationaryActive T) (actualOrdinaryStationaryActive T) ℝ:=
  let L:=actualFirstUncutLtree432 step data cutF T
  Lᵀ*L

def actualFirstUncutLinTreeVec432 (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(T:ActualStationaryPaperTree (N*2))
    (B:FirstStationaryPotential M):actualOrdinaryStationaryActive T→ℝ:=
  -((actualFirstUncutHtree432 step data cutF T)⁻¹ *ᵥ
    ((actualFirstUncutLtree432 step data cutF T)ᵀ *ᵥ actualFirstUncutE1_432 step data cutF 0 B))

def actualFirstUncutAlinear432 (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(T:ActualStationaryPaperTree (N*2))
    (B:FirstStationaryPotential M):FirstStationaryPotential (N*2):=
  fun e=>if h:e∈actualOrdinaryStationaryActive T then
    actualFirstUncutLinTreeVec432 step data cutF T B ⟨e,h⟩ else 0

/-- The complete physical cubic force at a fine active coordinate.
Taking derivative of E2 includes both hard mixed-link contributions
and true local soft predictor second jet. No derivative of Borel
selector, no affine ell freezing, and no extra canonical C3: its
complete signed polynomial already appears in Wilson E2. -/
def actualFirstUncutForce2_432 (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(T:ActualStationaryPaperTree (N*2))
    (A:FirstStationaryPotential (N*2))(B:FirstStationaryPotential M):
    actualOrdinaryStationaryActive T→ℝ:=
  let E1:=actualFirstUncutE1_432 step data cutF A B
  let E2:=actualFirstUncutE2_432 step data cutF A B
  let L:=actualFirstUncutLtree432 step data cutF T
  fun j=>let H:=actualOrdinaryStationaryActiveUnit T j
    ∑i,(L i j*E2 i+E1 i*(fderiv ℝ (fun t:ℝ=>
      actualFirstUncutE2_432 step data cutF (A+t • H) B i) 0 1))

def actualFirstUncutA2_432 (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(T:ActualStationaryPaperTree (N*2))
    (B:FirstStationaryPotential M):FirstStationaryPotential (N*2):=
  let A:=actualFirstUncutAlinear432 step data cutF T B
  let v:= -((actualFirstUncutHtree432 step data cutF T)⁻¹ *ᵥ
    actualFirstUncutForce2_432 step data cutF T A B)
  fun e=>if h:e∈actualOrdinaryStationaryActive T then v ⟨e,h⟩ else 0

/-- Actual full uncut physical stationary hard jet from the true
signed polynomial. Requires actual full tree gap and original
predictor and Wilson-match theorems upstream. Never substitute a
selected finite cut precision or choose arbitrary aLin/a2. -/
def actualFirstUncutStationaryHardJet432 (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(T:ActualStationaryPaperTree (N*2)):
    ActualFirstStationaryHardJet432 N M:=
  ⟨actualFirstUncutAlinear432 step data cutF T,actualFirstUncutA2_432 step data cutF T⟩

end Step17Source.Occupied.Marked
