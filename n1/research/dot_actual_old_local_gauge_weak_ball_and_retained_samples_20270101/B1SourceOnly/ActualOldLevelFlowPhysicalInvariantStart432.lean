import ActualOldLevelFlowPhysicalTests432
import ActualOldReadingFitInvariantResponseEight432
import LevelFlow.Initial

/-! Literal physical Start/Layer for merged #2831: all actual
incoming columns restrict to true root-invariant response space,
and actual original mass-zero Wick seed uses the SAME law,
stencil and Lift J. Raw extension is auxiliary and fixes actual
physical starts. No duplicate inverse or flow implementation. -/
noncomputable section
namespace LevelFlow
open ReadingFit WeightTurn LatticeGap LatticeCharacter ColumnTwist MeasureTheory
variable {A G:Type*}[AddCommGroup A][Module ℂ A]
variable (g:G→Module.End ℂ A)(T:Module.End ℂ A)
local notation "Y"=>actualOldRootInvariantArray432 g
variable (hT:∀k x,g k (T x)=T (g k x))
variable (Tst:Tests Y Field)
variable (B:Family Field A)(hB:∀n v α,B n v α∈Y)
local notation "Btrue"=>actualOldIncomingInvariantFamily432 g B hB
variable (d eligible:ℕ)(hd:d≤eligible)(piv:Tst.works Btrue eligible)
variable (ratio spacing:ℂ)(hr:ratio≠0)(hs:spacing≠0)

def actualOldPhysicalInvariantLayer432:Layer Field d where
  X:=Y
  tests:=Tst
  incoming:=Btrue
  eligible:=eligible
  fits:=hd
  pivots:=piv
  ratio:=ratio
  ratio_ne:=hr
  spacing:=spacing
  spacing_ne:=hs

local notation "L"=>actualOldPhysicalInvariantLayer432 g Tst B hB d eligible hd piv ratio spacing hr hs

variable {Ω Q:Type}[MeasurableSpace Ω][Fintype Q][DecidableEq Q]
variable (μ:Measure Ω)(S:Ω→Stencil Q)(J:Label→ₗ[ℂ]Raw)
variable (F0:ℕ→Raw→ₗ[ℂ] Responses A)

def actualOldPhysicalInvariantStart432:Start d where
  level:=L
  Ω:=Ω
  Q:=Q
  law:=μ
  stencil:=S
  lift:=J
  transfer:=fun n=>actualOldRawInvariantTransfer432 g T hT (F0 n)

local notation "St"=>actualOldPhysicalInvariantStart432 g T hT Tst B hB d eligible hd piv ratio spacing hr hs μ S J F0

/-- Universal Raw source equivariance on the auxiliary domain
follows from the genuine ambient complete original row grade.
The incoming symmetry and literal original lift are the actual
physical receipts; all arithmetic flow is supplied by #2831. -/
theorem actualOldPhysicalInvariantStart_regular432
    (hSpin:Tst.spin=quarter)
    (hSym:Tst.symmetry Btrue eligible)
    (hTurn:Tst.turn=actualOldInvariantArrayTurn432 g T hT)
    (h4:∀x,T (T (T (T x)))=x)(hLift:Lift J)
    (hF:∀m,0<m→m≤d→∀x α,F0 m (rawQuarter x) α=T (F0 m x α)):
    St.regular:=by
  refine ⟨⟨hSpin,hSym⟩,hLift,?_⟩
  intro m hm hmd x
  funext α
  change actualOldRawInvariantTransfer432 g T hT (F0 m) (rawQuarter x) α=
    Tst.turn (actualOldRawInvariantTransfer432 g T hT (F0 m) x α)
  rw [hTurn]
  exact actualOldRawInvariantTransfer_quarter432 g T hT (F0 m) h4 (hF m hm hmd) x α

/-- Exact SAME physical seed at each input weight: original mass-zero
projected Wick `start μ S (F0 n) J` is not replaced when we use
the invariant universal Raw extension for the native flow. -/
theorem actualOldPhysicalInvariantStart_seed432
    (h4:∀x,T (T (T (T x)))=x)
    (hPhys:∀m v α,start μ S (F0 m) J v α∈Y)(n:ℕ)(v:Label)(α:Multi):
    (St.seed n v α:A)=start μ S (F0 n) J v α:=
  actualOldInvariantStart_same432 g T hT μ S J (F0 n) h4 (hPhys n) v α

end LevelFlow
