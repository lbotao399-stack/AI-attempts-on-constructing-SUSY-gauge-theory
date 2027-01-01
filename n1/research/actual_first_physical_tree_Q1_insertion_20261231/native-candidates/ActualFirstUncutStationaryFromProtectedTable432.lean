import ActualFirstStationaryUncutWilsonJet432
import ActualFirstAllChannelMeasuredAffineTable432

/-! Actual first uncut signed stationary jets from the SAME literal
protected per-channel per-bond record used by selected dQ/Ahat.
Do not impose an independent global patch table, reuse nonflat z,
or conflate full H0 with selected A/Csym. Fixed physical tag and
true root/member/offset geometry are retained; flat derivatives use
the normalized minimizing branch at z=0. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix
open Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
  (cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)(Ucopy:Paper.GaugeField (N*2))

/-- True physical reference H center = cutN+1 (standard MID
center c_L after original centered shift). Bind same table, not
an arbitrary coordinate pivot. -/
variable (T:ActualFirstProtectedReferenceTable432 N M (I:=I) step hNM cutN (cutN+1) Ucopy)

def actualFirstStationaryNativeBond432 (cutOut:Paper.Lattice M)
    (e:Paper.Lattice M×Fin 4):RegisteredBond M.val:=
  ((siteEquiv M cutOut).symm (e.1+actualCenteredCoarseShift M cutOut),e.2)

/-- Same actual protected member roster, both endpoint patch roots,
chosen preliminary orders, exact straight L connector. The actual
flat first frame jets reconstruct z1/z2 rather than reuse stored
nonflat z_L,z_R. -/
def actualFirstTableStationaryRoster432 (D:ActualFirstProtectedBondRecord432 N (I:=I) step.L step.J):
    ActualOrdinaryBondStationaryRoster N.val step.L step.J I I where
  axis:=D.axis
  leftRoot:=D.r0
  rightRoot:=D.r0
  left:=D.member
  right:=D.member

/-- The true reference pulled MID degree1/2 cochains. Actual raw
hard2 map and signed center from original source, in exact native
MID cut chart used by the B1 per-bond derivative table. -/
def actualFirstTableStationaryMid1_432 (h:ActualOrdinaryStationaryChannel)
    (A:FirstStationaryPotential (N*2)):ActualFrameInput N.val:=
  let ctr:Paper.Lattice N:=fun _=>(((step.L-1)/2:ℕ):ZMod N.val)
  actualOrdinaryNativeStationaryPotential step.L cutN
    (actualOrdinarySignedPotential ctr h (actualFirstHardMid1_432 step.L cutN A))

def actualFirstTableStationaryMid2_432 (h:ActualOrdinaryStationaryChannel)
    (A:FirstStationaryPotential (N*2)):ActualFrameInput N.val:=
  let ctr:Paper.Lattice N:=fun _=>(((step.L-1)/2:ℕ):ZMod N.val)
  actualOrdinaryNativeStationaryPotential step.L cutN
    (actualOrdinarySignedPotential ctr h (actualFirstHardMid2_432 step.L cutN A))

def actualFirstTableStationaryQ1_432 (h:ActualOrdinaryStationaryChannel)
    (A:FirstStationaryPotential (N*2)):FirstStationaryPotential M:=
  fun e=>
    let D:=T.data h (actualFirstStationaryNativeBond432 cutOut e.1)
    let WL:=actualOrderedFrameTable D.rootL D.lift D.σL
    let WR:=actualOrderedFrameTable D.rootR D.lift D.σR
    let R:=actualFirstTableStationaryRoster432 step D
    actualOrdinaryPredictorK1 step.L step.J WL WR R
      (actualFirstTableStationaryMid1_432 step cutN h A) e.2

def actualFirstTableStationaryQ2_432 (h:ActualOrdinaryStationaryChannel)
    (A:FirstStationaryPotential (N*2)):FirstStationaryPotential M:=
  fun e=>
    let D:=T.data h (actualFirstStationaryNativeBond432 cutOut e.1)
    let WL:=actualOrderedFrameTable D.rootL D.lift D.σL
    let WR:=actualOrderedFrameTable D.rootR D.lift D.σR
    let R:=actualFirstTableStationaryRoster432 step D
    actualOrdinaryPredictorK1 step.L step.J WL WR R
      (actualFirstTableStationaryMid2_432 step cutN h A) e.2+
      actualOrdinaryPredictorK2 step.L step.J WL WR R
        (actualFirstTableStationaryMid1_432 step cutN h A) e.2

/-- Exact complete uncut signed Wilson/noise row jets, evaluated
with the actual per-channel protected record geometry, not a
separate arbitrary Q fit. Full top Wilson match remains the
analytic equality to the original signed C3+base coefficient. -/
def actualFirstTableUncutE1_432 (A:FirstStationaryPotential (N*2))
    (B:FirstStationaryPotential M):ActualFirstUncutStationaryRow432 N M→ℝ
  | .inl p=>actualOrdinaryStationaryF1 A p
  | .inr p=>
    let B0:=actualOrdinarySignedPotential 0 p.1 B
    actualOrdinaryStationaryChannelScale*Real.sqrt step.κ*
      (B0 p.2-actualFirstTableStationaryQ1_432 step hNM cutN cutOut Ucopy T p.1 A p.2)

def actualFirstTableUncutE2_432 (A:FirstStationaryPotential (N*2))
    (B:FirstStationaryPotential M):ActualFirstUncutStationaryRow432 N M→ℝ
  | .inl p=>actualOrdinaryStationaryF2 A p
  | .inr p=>
    let B0:=actualOrdinarySignedPotential 0 p.1 B
    let Q1:=actualFirstTableStationaryQ1_432 step hNM cutN cutOut Ucopy T p.1 A
    let Q2:=actualFirstTableStationaryQ2_432 step hNM cutN cutOut Ucopy T p.1 A
    actualOrdinaryStationaryChannelScale*Real.sqrt step.κ*
      (-Q2 p.2-(1/2:ℝ)*actualOrdinaryColorBracket
        (fun c=>B0 (p.2.1,c)) (fun c=>Q1 (p.2.1,c)) p.2.2)

variable (tree:ActualStationaryPaperTree (N*2))

def actualFirstTableUncutLtree432:
    Matrix (ActualFirstUncutStationaryRow432 N M) (actualOrdinaryStationaryActive tree) ℝ:=
  fun i j=>actualFirstTableUncutE1_432 step hNM cutN cutOut Ucopy T
    (actualOrdinaryStationaryActiveUnit tree j) 0 i

def actualFirstTableUncutHtree432:
    Matrix (actualOrdinaryStationaryActive tree) (actualOrdinaryStationaryActive tree) ℝ:=
  let L:=actualFirstTableUncutLtree432 step hNM cutN cutOut Ucopy T tree
  Lᵀ*L

def actualFirstTableUncutAlinear432 (B:FirstStationaryPotential M):FirstStationaryPotential (N*2):=
  let L:=actualFirstTableUncutLtree432 step hNM cutN cutOut Ucopy T tree
  let H:=actualFirstTableUncutHtree432 step hNM cutN cutOut Ucopy T tree
  let v:= -(H⁻¹ *ᵥ (Lᵀ *ᵥ actualFirstTableUncutE1_432 step hNM cutN cutOut Ucopy T 0 B))
  fun e=>if h:e∈actualOrdinaryStationaryActive tree then v ⟨e,h⟩ else 0

def actualFirstTableUncutForce2_432 (A:FirstStationaryPotential (N*2))
    (B:FirstStationaryPotential M):actualOrdinaryStationaryActive tree→ℝ:=
  let E1:=actualFirstTableUncutE1_432 step hNM cutN cutOut Ucopy T A B
  let E2:=actualFirstTableUncutE2_432 step hNM cutN cutOut Ucopy T A B
  let L:=actualFirstTableUncutLtree432 step hNM cutN cutOut Ucopy T tree
  fun j=>let H:=actualOrdinaryStationaryActiveUnit tree j
    ∑i,(L i j*E2 i+E1 i*(fderiv ℝ (fun t:ℝ=>
      actualFirstTableUncutE2_432 step hNM cutN cutOut Ucopy T (A+t • H) B i) 0 1))

def actualFirstTableUncutA2_432 (B:FirstStationaryPotential M):FirstStationaryPotential (N*2):=
  let A:=actualFirstTableUncutAlinear432 step hNM cutN cutOut Ucopy T tree B
  let H:=actualFirstTableUncutHtree432 step hNM cutN cutOut Ucopy T tree
  let v:= -(H⁻¹ *ᵥ actualFirstTableUncutForce2_432 step hNM cutN cutOut Ucopy T tree A B)
  fun e=>if h:e∈actualOrdinaryStationaryActive tree then v ⟨e,h⟩ else 0

/-- Exact measured chain input from the true per-bond protected
record geometry and full uncut physical stationary tree. Native
positive gap and true nonlinear Q2/IFT source still required; no
use of the selected nonflat A or Csym as stationary precision. -/
def actualFirstTableUncutStationaryHardJet432:ActualFirstStationaryHardJet432 N M:=
  ⟨actualFirstTableUncutAlinear432 step hNM cutN cutOut Ucopy T tree,
    actualFirstTableUncutA2_432 step hNM cutN cutOut Ucopy T tree⟩

end Step17Source.Occupied.Marked
