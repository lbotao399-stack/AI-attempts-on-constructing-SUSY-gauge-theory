import ActualExplicitOriginalPackingCompatibilityJan02
import B7ActualOldRareSeparateProfileOriginalIdentity432

/-! Original §11.1(5) finite dependent role variants. Exactly one
representative of each vanishing factor is selected; repeated link
argument occurrences retain list positions. Raw/principal have no
representative. Source-only pending actual native replay. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
noncomputable section

def actualExplicitRareAtJan02 (a:List ℝ)(i:Fin a.length):ℝ:=
  (1-a.get i)*(a.take i.val).prod

/-- Sole raw on failed remote; principal or one original
companion representative on success. Empty list means no companion. -/
def ActualExplicitEAlternativeJan02 (remote:Bool)(m:ℕ):Type:=
  if remote then Unit ⊕ Fin m else Unit

instance actualExplicitEAlternativeFiniteJan02 (remote:Bool)(m:ℕ):
    Fintype (ActualExplicitEAlternativeJan02 remote m):=by
  cases remote with
  | false=>change Fintype Unit; infer_instance
  | true=>change Fintype (Unit⊕Fin m); infer_instance

def actualExplicitEAlternativeCompanionJan02 (remote:Bool)(m:ℕ)
    (e:ActualExplicitEAlternativeJan02 remote m):Bool:=by
  cases remote with
  | false=>exact false
  | true=>
    change Unit⊕Fin m at e
    exact match e with | .inl _=>false | .inr _=>true

def actualExplicitEAlternativeRepresentativeJan02 (remote:Bool)(m:ℕ)
    (e:ActualExplicitEAlternativeJan02 remote m):Option (Fin m):=by
  cases remote with
  | false=>exact none
  | true=>
    change Unit⊕Fin m at e
    exact match e with | .inl _=>none | .inr j=>some j

theorem actualExplicitEAlternativeRepSomeJan02(remote:Bool)(m:ℕ)
    (e:ActualExplicitEAlternativeJan02 remote m):
    actualExplicitEAlternativeCompanionJan02 remote m e=true↔
      ∃i,actualExplicitEAlternativeRepresentativeJan02 remote m e=some i:=by
  cases remote with
  | false=>simp [actualExplicitEAlternativeCompanionJan02,actualExplicitEAlternativeRepresentativeJan02]
  | true=>
    change Unit⊕Fin m at e
    cases e <;> simp [actualExplicitEAlternativeCompanionJan02,actualExplicitEAlternativeRepresentativeJan02]

/-- Same actual physical Gaussian profile on common Used chart. -/
variable {N:ℕ+}{I RR:Type}[Fintype I][DecidableEq I][Fintype RR]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)
variable (χrare:Link N.val→ℝ→ℝ)
def actualExplicitRareValueJan02 (args:List (Link N.val))(i:Fin args.length)(z:A.used→ℝ):ℝ:=
  (1-actualOldRareProfile432 A χrare z (args.get i))*
    ((args.take i.val).map (actualOldRareProfile432 A χrare z)).prod

def actualExplicitRareJointJan02(args:List (Link N.val))(z:A.used→ℝ):ℝ:=
  (args.map (actualOldRareProfile432 A χrare z)).prod

/-- Numerical receiver for the exact original ordered argument
list and its stored ordinal. A genuine selected representative
has a Fin witness; malformed local records have no such factor
and are rejected by the structural master. -/
def actualExplicitRareValueOrdinalJan02(args:List (Link N.val))(i:ℕ)(z:A.used→ℝ):ℝ:=
  if h:i<args.length then actualExplicitRareValueJan02 A χrare args ⟨i,h⟩ z else 0

theorem actualExplicitRareValueOrdinalExactJan02
    (args:List (Link N.val))(i:Fin args.length)(z:A.used→ℝ):
    actualExplicitRareValueOrdinalJan02 A χrare args i.val z=
      actualExplicitRareValueJan02 A χrare args i z:=by
  simp [actualExplicitRareValueOrdinalJan02,i.isLt]

/-- Empty original list: joint profile one, so strict zero-region
proves the factor zero. No phantom representative. -/
theorem actualExplicitEmptyRareZeroJan02(z:A.used→ℝ)(H:ℂ)
    (hzero:actualExplicitRareJointJan02 A χrare [] z≠0→H=0):H=0:=by
  apply hzero
  simp [actualExplicitRareJointJan02]

end
end Step17Source.Occupied.Marked
