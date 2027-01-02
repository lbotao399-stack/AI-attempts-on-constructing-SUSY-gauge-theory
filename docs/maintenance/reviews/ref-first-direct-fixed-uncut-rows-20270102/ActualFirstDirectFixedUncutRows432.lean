import ActualFirstFixedReferenceGraphReentry432
import ActualFirstDeterministicPredictorJets432
import ActualFirstUncutStationaryFromProtectedTable432

/-!
Source-only direct fixed-reference uncut stationary row replacement.
Use the complete physical rooted predictor Q1/Q2 evaluator, not the
opaque imported native predictor K2.  Fine rows and all original
signed channel/noise factors are the existing physical uncut source.
The direct quadratic force takes an exact algebraic central
polarization of its homogeneous degree-two row: no derivative of a
selector and no arbitrary selected Gaussian inverse.  Native source
elaboration and full physical registration remain to be replayed.
-/
noncomputable section
namespace Step17Source.Occupied.Marked.FixedReferenceFirst
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open Step17Source.Occupied.Marked.DeterministicPredictorJets
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
open Matrix

variable {N M:ℕ+}
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
local instance : NeZero (N*2).val := ⟨(N*2).ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
variable (cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)
variable (Ref:ActualFixedStationaryReferenceTable432 (N:=N)(M:=M) step hNM cutN)

/-- Literal same native signed MID hard first cochain, but directly
evaluated by the actual complete physical record formula. -/
def actualFixedDirectQ1_432 (h:ActualOrdinaryStationaryChannel)
    (A:FirstStationaryPotential (N*2)):FirstStationaryPotential M :=
  fun e=>
    let D:=Ref.table.data h (actualFirstStationaryNativeBond432 cutOut e.1)
    let V:=actualFirstTableStationaryMid1_432 step cutN h A
    actualRecordQ1 D (fun c f=>V (f,c)) e.2

/-- Composed hard+soft degree two keeps both the exact hard BCH
and the intrinsic physical soft second jet. -/
def actualFixedDirectQ2_432 (h:ActualOrdinaryStationaryChannel)
    (A:FirstStationaryPotential (N*2)):FirstStationaryPotential M :=
  fun e=>
    let D:=Ref.table.data h (actualFirstStationaryNativeBond432 cutOut e.1)
    let V1:=actualFirstTableStationaryMid1_432 step cutN h A
    let V2:=actualFirstTableStationaryMid2_432 step cutN h A
    actualRecordQ1 D (fun c f=>V2 (f,c)) e.2+
      actualRecordQ2 D (fun c f=>V1 (f,c)) e.2

/-- Top exact Wilson through degree three AFTER complete canonical
C3 matching: the original direct fine F1 and F2 appear once.
Actual signed soft noise and the single positive channel scale
are unchanged. -/
def actualFixedDirectE1_432 (A:FirstStationaryPotential (N*2))
    (B:FirstStationaryPotential M):ActualFirstUncutStationaryRow432 N M→ℝ
  | .inl p=>actualOrdinaryStationaryF1 A p
  | .inr p=>
    let B0:=actualOrdinarySignedPotential 0 p.1 B
    actualOrdinaryStationaryChannelScale*Real.sqrt step.κ*
      (B0 p.2-actualFixedDirectQ1_432 step hNM cutN cutOut Ref p.1 A p.2)

def actualFixedDirectE2_432 (A:FirstStationaryPotential (N*2))
    (B:FirstStationaryPotential M):ActualFirstUncutStationaryRow432 N M→ℝ
  | .inl p=>actualOrdinaryStationaryF2 A p
  | .inr p=>
    let B0:=actualOrdinarySignedPotential 0 p.1 B
    let Q1:=actualFixedDirectQ1_432 step hNM cutN cutOut Ref p.1 A
    let Q2:=actualFixedDirectQ2_432 step hNM cutN cutOut Ref p.1 A
    actualOrdinaryStationaryChannelScale*Real.sqrt step.κ*
      (-Q2 p.2-(1/2:ℝ)*DeterministicPredictorJets.colorBracket
        (fun c=>B0 (p.2.1,c)) (fun c=>Q1 (p.2.1,c)) p.2.2)

variable (tree:ActualStationaryPaperTree (N*2))
local notation "E1"=>actualFixedDirectE1_432 step hNM cutN cutOut Ref
local notation "E2"=>actualFixedDirectE2_432 step hNM cutN cutOut Ref

def actualFixedDirectLtree432 :
    Matrix (ActualFirstUncutStationaryRow432 N M)
      (actualOrdinaryStationaryActive tree) ℝ :=
  fun i j=>E1 (actualOrdinaryStationaryActiveUnit tree j) 0 i

def actualFixedDirectHtree432 :
    Matrix (actualOrdinaryStationaryActive tree) (actualOrdinaryStationaryActive tree) ℝ :=
  let L:=actualFixedDirectLtree432 step hNM cutN cutOut Ref tree
  Lᵀ*L

def actualFixedDirectAlinear432 (B:FirstStationaryPotential M):
    FirstStationaryPotential (N*2) :=
  let L:=actualFixedDirectLtree432 step hNM cutN cutOut Ref tree
  let H:=actualFixedDirectHtree432 step hNM cutN cutOut Ref tree
  let v:= -(H⁻¹ *ᵥ (Lᵀ *ᵥ E1 0 B))
  fun e=>if h:e∈actualOrdinaryStationaryActive tree then v ⟨e,h⟩ else 0

/-- Since every actual E2 is jointly homogeneous quadratic in A,B
on this exact no-hole reference, [E2(A+e,B)−E2(A−e,B)]/2 is its exact
directional derivative. This is finite algebra, not a numerical
finite difference at a nonlinear physical point. -/
def actualFixedDirectForce2_432 (A:FirstStationaryPotential (N*2))
    (B:FirstStationaryPotential M):actualOrdinaryStationaryActive tree→ℝ :=
  let L:=actualFixedDirectLtree432 step hNM cutN cutOut Ref tree
  fun j=>
    let e:=actualOrdinaryStationaryActiveUnit tree j
    ∑i,(L i j*E2 A B i+E1 A B i*((E2 (A+e) B i-E2 (A-e) B i)/2))

def actualFixedDirectA2_432 (B:FirstStationaryPotential M):
    FirstStationaryPotential (N*2) :=
  let A:=actualFixedDirectAlinear432 step hNM cutN cutOut Ref tree B
  let H:=actualFixedDirectHtree432 step hNM cutN cutOut Ref tree
  let v:= -(H⁻¹ *ᵥ actualFixedDirectForce2_432 step hNM cutN cutOut Ref tree A B)
  fun e=>if h:e∈actualOrdinaryStationaryActive tree then v ⟨e,h⟩ else 0

/-- FULL raw physical logarithmic jet, after the exact primary
relative copied coordinate conversion. The hard product and fixed
measured stationary chain consume it without an extra copied factor. -/
def actualFixedDirectHardJet432 :ActualFirstStationaryHardJet432 N M :=
  ⟨actualFixedDirectAlinear432 step hNM cutN cutOut Ref tree,
    actualFixedDirectA2_432 step hNM cutN cutOut Ref tree⟩

end Step17Source.Occupied.Marked.FixedReferenceFirst
