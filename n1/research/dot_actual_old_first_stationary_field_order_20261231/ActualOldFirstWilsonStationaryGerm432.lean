import ActualOldSingleGridGaugeHistory432
import ActualOrdinaryStationaryFullPhysicalJet432

/-! Original OLD single-grid first stationary germ. The incoming
bare Wilson field has no inherited C3 or C4. Its full unit gauge
action is Wilson, not the target hard-two compound action.
Use actual ordinary predictor K1/K2 and genuine old tree, with
the actual 384 physical orientation channels. The derivatives of
the full stationary physical state are obtained directly from
the literal first two residual degrees. No free A0 or Gout matrix.
Native source-only; exact actual tree gap separate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

/-- Bare initial H=I, so the physical gauge square is exactly
one unit Wilson curvature square through cubic order.
Do not count cd and ell as separate copies of the Wilson row.
The actual noise row is the one genuine ordinary step. -/
abbrev OldWilsonRow (N M:ℕ+) :=
  ActualOrdinaryStationaryChannel×
    ((Paper.Lattice N×HistTwo×Fin 3)⊕(Paper.Lattice M×Fin 4×Fin 3))

def actualOldFirstWilsonE1
    (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(A:FirstStationaryPotential N)(B:FirstStationaryPotential M):
    OldWilsonRow N M→ℝ:=
  fun i=>
    let center:Paper.Lattice N:=fun _=>(((step.L-1)/2:ℕ):ZMod N.val)
    let A':=actualOrdinarySignedPotential center i.1 A
    let B':=actualOrdinarySignedPotential 0 i.1 B
    actualOrdinaryStationaryChannelScale*
      match i.2 with
      | .inl p=>actualOrdinaryStationaryF1 A' p
      | .inr b=>Real.sqrt step.κ*actualOrdinaryStationaryNoise1 step data cutF A' B' b

def actualOldFirstWilsonE2
    (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(A:FirstStationaryPotential N)(B:FirstStationaryPotential M):
    OldWilsonRow N M→ℝ:=
  fun i=>
    let center:Paper.Lattice N:=fun _=>(((step.L-1)/2:ℕ):ZMod N.val)
    let A':=actualOrdinarySignedPotential center i.1 A
    let B':=actualOrdinarySignedPotential 0 i.1 B
    actualOrdinaryStationaryChannelScale*
      match i.2 with
      | .inl p=>actualOrdinaryStationaryF2 A' p
      | .inr b=>Real.sqrt step.κ*actualOrdinaryStationaryNoise2 step data cutF A' B' b

def actualOldFirstWilsonL
    (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(T:ActualStationaryPaperTree N):
    Matrix (OldWilsonRow N M) (actualOrdinaryStationaryActive T) ℝ:=
  fun i j=>actualOldFirstWilsonE1 step data cutF (actualOrdinaryStationaryActiveUnit T j) 0 i

def actualOldFirstWilsonH
    (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(T:ActualStationaryPaperTree N):
    Matrix (actualOrdinaryStationaryActive T) (actualOrdinaryStationaryActive T) ℝ:=
  let L:=actualOldFirstWilsonL step data cutF T
  Lᵀ*L

/-- Native exact finite first stationary linear solution, instead
of assigning a Fourier kernel from the hard-two predecessor.
Actual original gauge tree/gradient and harmonic Q response
give invertibility of this same Hessian, a separate source. -/
def actualOldFirstWilsonA1
    (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(T:ActualStationaryPaperTree N)(B:FirstStationaryPotential M):
    FirstStationaryPotential N:=
  let L:=actualOldFirstWilsonL step data cutF T
  let v:= -((actualOldFirstWilsonH step data cutF T)⁻¹ *ᵥ
    (Lᵀ *ᵥ actualOldFirstWilsonE1 step data cutF 0 B))
  fun e=>if h:e∈actualOrdinaryStationaryActive T then v ⟨e,h⟩ else 0

/-- Complete literal cubic force, no inherited C3 at the
first old physical regulator. Differentiate E1·E2 on the true
active coordinate and actual B, not the absolute path cap. -/
def actualOldFirstWilsonForce2
    (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(T:ActualStationaryPaperTree N)
    (A:FirstStationaryPotential N)(B:FirstStationaryPotential M):
    actualOrdinaryStationaryActive T→ℝ:=
  let E1:=actualOldFirstWilsonE1 step data cutF A B
  let E2:=actualOldFirstWilsonE2 step data cutF A B
  let L:=actualOldFirstWilsonL step data cutF T
  fun j=>
    let H:=actualOrdinaryStationaryActiveUnit T j
    ∑i,L i j*E2 i+E1 i*(fderiv ℝ
      (fun t:ℝ=>actualOldFirstWilsonE2 step data cutF (A+t • H) B i) 0 1)

def actualOldFirstWilsonA2
    (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(T:ActualStationaryPaperTree N)(B:FirstStationaryPotential M):
    FirstStationaryPotential N:=
  let A:=actualOldFirstWilsonA1 step data cutF T B
  let v:= -((actualOldFirstWilsonH step data cutF T)⁻¹ *ᵥ
    actualOldFirstWilsonForce2 step data cutF T A B)
  fun e=>if h:e∈actualOrdinaryStationaryActive T then v ⟨e,h⟩ else 0

/-- Exact old stationary graph/log two-jet field on the same
genuinely selected old fine forest. Output exp B from the literal
ordinary stationary coarse germ. -/
def actualOldFirstWilsonFineGerm
    (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(T:ActualStationaryPaperTree N)(B:FirstStationaryPotential M):
    Paper.GaugeField N:=
  let A:=actualOldFirstWilsonA1 step data cutF T B+
    actualOldFirstWilsonA2 step data cutF T B
  fun e=>HeldHaar.ownerLink (actualFrameExpGroup (fun c=>A (e,c)))

end Step17Source.Occupied.Marked
