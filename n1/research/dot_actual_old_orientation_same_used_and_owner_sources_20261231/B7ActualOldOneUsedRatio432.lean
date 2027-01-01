import B7ActualOldChronologicalOneUsedStage432
import ActualOldReverseHeldWeightedAffineOwnerValues432
import ActualSelectedRatioOccurrence432

/-! Literal original old ratio chains on the SAME actual selected
chronological chart. Labels live on global active coordinates
BEFORE graph/Used determination; afterwards restrict only their
endpoints to actual Used, retaining all full Gram/window chain
indices. No inverse of selected principal precision is used
in the ratio exponent. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualPhysicalWindowResidual851 XuGap.ActualRatioEndpointEnvelope851
  XuGap.ActualSelectedWindowMean851 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix

variable {I G:Type}[DecidableEq I]
variable (U:Finset I)

/-- Keep exact original global active endpoint and physical
ordered full chain. The selected Used proof is true recorded
explicit coordinate membership, even when endpoints coincide. -/
def actualOldRatioRestrictLabel432(q:RatioLabel G I)
    (hq:∀i∈ratioEndpoints q,i∈U):RatioLabel G U:=
  match q with
  | .linear i=>.linear ⟨i,hq i (by simp [ratioEndpoints])⟩
  | .quadratic i j x l=>
    .quadratic ⟨i,hq i (by simp [ratioEndpoints])⟩
      ⟨j,hq j (by simp [ratioEndpoints])⟩ x l

def actualOldRatioForgetLabel432(q:RatioLabel G U):RatioLabel G I:=
  match q with
  | .linear i=>.linear i.val
  | .quadratic i j x l=>.quadratic i.val j.val x l

theorem actualOldRatioRestrictForget432(q:RatioLabel G I)
    (hq:∀i∈ratioEndpoints q,i∈U):
    actualOldRatioForgetLabel432 U (actualOldRatioRestrictLabel432 U q hq)=q:=by
  cases q <;> rfl

theorem actualOldRatioRestrictEndpoints432(q:RatioLabel G I)
    (hq:∀i∈ratioEndpoints q,i∈U):
    (ratioEndpoints (actualOldRatioRestrictLabel432 U q hq)).map Subtype.val=
      ratioEndpoints q:=by cases q <;> rfl

variable {N:ℕ+}{R:Type}[Fintype I][Fintype R]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "Col"=>Link N.val×Fin 3
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I R)
variable (L:ℕ)(r:ℝ)
local notation "Gram"=>fullSelectedGram A.w A.rows
local notation "Src"=>fullSelectedSource A.w A.rows
local notation "Win"=>actualOldReversePhysicalAllWindows432 (N:=N) L r
local notation "g"=> (Real.sqrt A.y)⁻¹
local notation "Used"=>A.used

def actualOldRatioUsedLoc432:Used↪Col:=
  ⟨fun i=>A.w.loc i.val,fun i j h=>Subtype.ext (A.w.loc.injective h)⟩

/-- Exact full coefficient of old linear or quadratic ratio occurrence
with true physical endpoints in Used. All intermediate full native
Gram/E indices unchanged; same actual y comparison g. -/
def actualOldOneUsedRatioCoefficient432(β:ℂ)(q:RatioLabel Col I)
    (hq:∀i∈ratioEndpoints q,i∈Used):ℂ:=
  ratioCoefficient Gram Win Src β g (actualOldRatioUsedLoc432 A)
    (actualOldRatioRestrictLabel432 Used q hq)

theorem actualOldOneUsedRatioCoefficient_exact432(β:ℂ)(q:RatioLabel Col I)
    (hq:∀i∈ratioEndpoints q,i∈Used):
    actualOldOneUsedRatioCoefficient432 A L r β q hq=
      ratioCoefficient Gram Win Src β g A.w.loc q:=by
  cases q <;> rfl

theorem actualOldOneUsedRatioReadExact432(q:RatioLabel Col I)
    (hq:∀i∈ratioEndpoints q,i∈Used):
    ratioFullReads (actualOldRatioUsedLoc432 A) (actualOldRatioRestrictLabel432 Used q hq)=
      ratioFullReads A.w.loc q:=by cases q <;> rfl

variable {Γ:Type}[Fintype Γ](lab:Γ↪RatioLabel Col I)
variable (hEnds:∀γ i,i∈ratioEndpoints (lab γ)→i∈Used)

/-- Same actual chosen ordered ratio labels inject after endpoint
restriction: forget recovers each original distinct occurrence. -/
def actualOldOneUsedRatioLabels432:Γ↪RatioLabel Col Used where
  toFun γ:=actualOldRatioRestrictLabel432 Used (lab γ) (hEnds γ)
  inj' γ γ' h:=lab.injective (by
    have hh:=congrArg (actualOldRatioForgetLabel432 Used) h
    simpa [actualOldRatioRestrictForget432] using hh)

local notation "Labs"=>actualOldOneUsedRatioLabels432 A lab hEnds

def actualOldOneUsedRatioMayer432(β:ℂ)(γ:Γ)(z:Used→ℝ):ℂ:=
  selectedRatioMayer Gram Win Src β g (actualOldRatioUsedLoc432 A) Labs γ z

def actualOldOneUsedRatioF0432(β:ℂ)(γ:Γ)(z:Used→ℝ):ℝ:=
  selectedRatioF0 Gram Win Src β g (actualOldRatioUsedLoc432 A) Labs γ z

def actualOldOneUsedRatioX432(β:ℂ)(γ:Γ):ℝ:=
  ratioPrice Gram Win Src β g (actualOldRatioUsedLoc432 A) (Labs γ)

def actualOldOneUsedRatioD432(γ:Γ)(i:Used):ℝ:=
  endpointMult (ratioEndpoints (Labs γ)) i

/-- Original pointwise selected ratio envelope exactly on this
same actual one-used chart. The half-coefficient row/column
sum over full true chains and coordinate incidence is the
existing literal physical smallness supplier. -/
theorem actualOldOneUsedRatioPointwise432(β:ℂ)
    (small:∀γ,actualOldOneUsedRatioX432 A L r lab hEnds β γ≤1)
    (γ:Γ)(z:Used→ℝ):
    ‖actualOldOneUsedRatioMayer432 A L r lab hEnds β γ z‖≤
      actualOldOneUsedRatioF0432 A L r lab hEnds β γ z:=
  selectedRatioF0_bound Gram Win Src β g (actualOldRatioUsedLoc432 A) Labs small γ z

theorem actualOldOneUsedRatioEndpointMass432(γ:Γ):
    (∑i:Used,actualOldOneUsedRatioD432 A lab hEnds γ i)≤2:=
  selectedRatioEndpointMass (Labs γ)

theorem actualOldOneUsedRatioCoordinateSmall432(β:ℂ)(H Kc:ℝ)
    (reserve:32*H≤1/(2*Kc))
    (hit:∀i:Used,(∑γ,if i∈ratioEndpoints (Labs γ) then
      actualOldOneUsedRatioX432 A L r lab hEnds β γ else 0)≤H)(i:Used):
    16*(∑γ,actualOldOneUsedRatioD432 A lab hEnds γ i*
      actualOldOneUsedRatioX432 A L r lab hEnds β γ)≤1/(2*Kc):=
  selectedRatioCoordinateSmall Gram Win Src β g (actualOldRatioUsedLoc432 A) Labs H Kc
    reserve hit i

theorem actualOldOneUsedRatioF0_exact432(β:ℂ)(γ:Γ)(z:Used→ℝ):
    actualOldOneUsedRatioF0432 A L r lab hEnds β γ z =
      actualOldOneUsedRatioX432 A L r lab hEnds β γ*
        Real.exp (2*actualOldOneUsedRatioX432 A L r lab hEnds β γ*
          (1+∑i:Used,actualOldOneUsedRatioD432 A lab hEnds γ i*(z i)^2)):=by
  unfold actualOldOneUsedRatioF0432 selectedRatioF0 actualRatioEnvelope
    actualOldOneUsedRatioX432 actualOldOneUsedRatioD432
  rw [actualEndpointQuadratic]

end Step17Source.Occupied.Marked
