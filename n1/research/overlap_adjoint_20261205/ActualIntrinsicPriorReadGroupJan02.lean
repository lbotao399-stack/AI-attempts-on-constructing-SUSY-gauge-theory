import ActualIntrinsicLocalPriorReadSourceJan02
import ActualIntrinsicCrossPrimaryFirstReadJan02

/-! Actual old grouped-prior read factorization for different
selected mult/Kset/O and shape banks. The geometry retains the
numbered exponent ordinal, but the literal prior read of a
grouped E label uses only that label and the selected first marks.
No new prior source, no outside callback. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
variable {Nprev N M:ℕ+}
local instance : NeZero Nprev.val:=⟨Nprev.ne_zero⟩
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "NS"=>Slot M.val
local notation "FS"=>Slot N.val
local notation "Read"=>ActualOldPhysicalRead432 N.val M.val
local notation "PriorRead"=>ActualOldPhysicalRead432 Nprev.val N.val
local notation "Bs"=>Finset (SignedSlot FS)
variable {E K Optional Mark Q:Type}[Fintype E][DecidableEq E][DecidableEq K]
  [DecidableEq Optional][DecidableEq Q][DecidableEq Mark]
variable [LinearOrder NS][DecidableEq NS]
variable (D SL:PathMatrix NS NS)
local instance : Fintype (ActualPostGraphKey D):=by
  letI:∀i j:NS,Fintype (D.Path i j):=D.finite i j
  infer_instance
local instance : Fintype (ActualClosedScalarKey SL):=by
  letI:∀i:NS,Fintype (SL.Path i i):=fun i=>SL.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey D):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey SL):=Classical.decEq _
variable (mult:ActualStageExponentKey D SL E→ℕ)
local notation "Role"=>ActualOldComponentInheritedRole432 (K:=K)(Optional:=Optional) D SL mult
variable (priorShape:ActualExplicitPriorEmissionShapeJan02 Q E K Mark PriorRead)

/-- Physical grouping projection for the numerical prior read
only. Distinct numbered copies are NOT identified in the
component/assignment roster or factorial. -/
def actualIntrinsicPriorReadGroupJan02(role:Role):E⊕(Optional⊕K):=
  match role with
  | .inl e=>.inl e.1
  | .inr q=>.inr q

def actualIntrinsicPriorGroupedRoleReadJan02
    (g:E⊕(Optional⊕K))(I:Finset Mark):List Read:=
  match g with
  | .inl e=>((priorShape.keys.filter
      (fun q=>decide (priorShape.emission q=.inl e))).flatMap
      (fun q=>priorShape.reads q I)).flatMap actualEmittedPriorDecodeJan02
  | .inr (.inr k)=>((priorShape.keys.filter
      (fun q=>decide (priorShape.emission q=.inr k))).flatMap
      (fun q=>priorShape.reads q I)).flatMap actualEmittedPriorDecodeJan02
  | .inr (.inl _)=>[]

/-- Exact original local grouped read, definally, on every role. -/
theorem actualIntrinsicPriorRoleReadGroupExactJan02(role:Role)(I:Finset Mark)(b:Bs):
    actualIntrinsicLocalPriorRoleReadJan02 D SL mult priorShape role I b=
      actualIntrinsicPriorGroupedRoleReadJan02 (Optional:=Optional) priorShape
        (actualIntrinsicPriorReadGroupJan02 D SL mult role) I:=by
  rcases role with e|⟨o|k⟩ <;> rfl

/-- The original fresh global prior decoder has the same literal
whole ordered prior q source when its actual retained read
decoder is the documented prior output-only adapter. The
numbered first labels remain separately certified. -/
theorem actualIntrinsicPriorGlobalFreshReadGroupExactJan02
    (role:Role)(I:Finset Mark)(b:Bs)
    (decode:PriorRead→List Read)
    (hdecode:decode=actualEmittedPriorDecodeJan02):
    (match role with
      | .inl e=>((priorShape.keys.filter (fun q=>decide (priorShape.emission q=.inl e.1))).flatMap
          (fun q=>priorShape.reads q I)).flatMap decode
      | .inr (.inr k)=>((priorShape.keys.filter (fun q=>decide (priorShape.emission q=.inr k))).flatMap
          (fun q=>priorShape.reads q I)).flatMap decode
      | .inr (.inl _)=>[])=
      actualIntrinsicPriorGroupedRoleReadJan02 (Optional:=Optional) priorShape
        (actualIntrinsicPriorReadGroupJan02 D SL mult role) I:=by
  subst decode
  rcases role with e|⟨o|k⟩ <;> rfl

end Step17Source.Occupied.Marked
