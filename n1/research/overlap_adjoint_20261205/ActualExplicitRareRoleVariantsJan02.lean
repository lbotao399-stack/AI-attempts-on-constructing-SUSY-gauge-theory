import ActualExplicitOriginalPackingCompatibilityJan02
import ActualOldOccupiedPhysicalGuardedPrior432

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

theorem actualExplicitEAlternativeCompanionFromOrdinalJan02(remote:Bool)(m:ℕ)
    (e:ActualExplicitEAlternativeJan02 remote m):
    actualExplicitEAlternativeCompanionJan02 remote m e=
      ((actualExplicitEAlternativeRepresentativeJan02 remote m e).map Fin.val).isSome:=by
  cases remote with
  | false=>rfl
  | true=>
    change Unit⊕Fin m at e
    cases e <;> rfl

theorem actualExplicitEAlternativeOrdinalSomeValidJan02(remote:Bool)(m:ℕ)
    (e:ActualExplicitEAlternativeJan02 remote m)(i:ℕ)
    (h:(actualExplicitEAlternativeRepresentativeJan02 remote m e).map Fin.val=some i):
    remote=true∧i<m:=by
  cases remote with
  | false=>simp [actualExplicitEAlternativeRepresentativeJan02] at h
  | true=>
    change Unit⊕Fin m at e
    cases e with
    | inl u=>simp [actualExplicitEAlternativeRepresentativeJan02] at h
    | inr a=>
      have hi:a.val=i:=by simpa [actualExplicitEAlternativeRepresentativeJan02] using h
      exact ⟨rfl,hi ▸ a.isLt⟩

/-- The actual fixed remote decision plus the optional original
representative ordinal recovers the sole raw/principal or companion
choice. No outside completion or numeric zero detection. -/
theorem actualExplicitEAlternativeOrdinalInjectiveJan02(remote:Bool)(m:ℕ):
    Function.Injective (fun e:ActualExplicitEAlternativeJan02 remote m=>
      (actualExplicitEAlternativeRepresentativeJan02 remote m e).map Fin.val):=by
  cases remote with
  | false=>
    intro a b _
    exact Subsingleton.elim a b
  | true=>
    intro a b h
    change Unit⊕Fin m at a b
    cases a <;> cases b <;>
      simp [actualExplicitEAlternativeRepresentativeJan02] at h ⊢
    exact Fin.ext h

/-- Construct the actual dependent rare alternative from its
recorded original optional ordinal, with the real remote decision
and argument-list length. A failed remote has only none. -/
def actualExplicitEAlternativeFromOrdinalJan02(remote:Bool)(m:ℕ)(r:Option ℕ)
    (h:∀i,r=some i→remote=true∧i<m):ActualExplicitEAlternativeJan02 remote m:=by
  cases remote with
  | false=>exact ()
  | true=>
    change Unit⊕Fin m
    exact match hr:r with
      | none=>.inl ()
      | some i=>.inr ⟨i,(h i hr).2⟩

theorem actualExplicitEAlternativeFromOrdinalExactJan02(remote:Bool)(m:ℕ)(r:Option ℕ)
    (h:∀i,r=some i→remote=true∧i<m):
    (actualExplicitEAlternativeRepresentativeJan02 remote m
      (actualExplicitEAlternativeFromOrdinalJan02 remote m r h)).map Fin.val=r:=by
  cases remote with
  | false=>
    cases hr:r with
    | none=>rfl
    | some i=>exact False.elim (Bool.false_ne_true (h i hr).1)
  | true=>
    cases r <;> rfl

/-- Same actual physical Gaussian profile on common Used chart. -/
variable {N:ℕ+}{I RR:Type}[Fintype I][DecidableEq I][Fintype RR]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)
variable (χrare:Link N.val→ℝ→ℝ)
/-- The original small-noise profile is on the true standardized
whole-color noise of the same Used field. Define the direct
original §11.1(5) expression here rather than importing the
missing historical alias. No equality to an unavailable alias
is asserted. -/
def actualExplicitPhysicalRareProfileJan02(z:A.used→ℝ)(e:Link N.val):ℝ:=
  χrare e (actualOldOccupiedUsedNoiseRadius432 A z e)

def actualExplicitRareValueJan02 (args:List (Link N.val))(i:Fin args.length)(z:A.used→ℝ):ℝ:=
  (1-actualExplicitPhysicalRareProfileJan02 A χrare z (args.get i))*
    ((args.take i.val).map (actualExplicitPhysicalRareProfileJan02 A χrare z)).prod

def actualExplicitRareJointJan02(args:List (Link N.val))(z:A.used→ℝ):ℝ:=
  (args.map (actualExplicitPhysicalRareProfileJan02 A χrare z)).prod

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

section CompanionPlateau
variable {E K Mark Q PriorRead:Type}[Fintype E][DecidableEq E]
  [Fintype Mark][LinearOrder Mark][LinearOrder (SignedSlot (Slot N.val))]
variable (mult:E→ℕ)
local notation "Copy"=>Σe:E,Fin(mult e)
variable (R:ActualOldOccupiedPriorGuardGeometry432 A mult (K:=K))
variable (tIn:ℝ)(χhard χint:Link N.val→ℝ→ℝ)
variable (margin:∀c z,R.remote c=true→
    actualOldOccupiedIntProduct432 A χint (R.Eint c) z≠0→
    actualOldOccupiedIncomingGood432 (A.rawNative z) tIn (R.ESupport c)=true∧
    actualOldOccupiedHardProduct432 A χhard (R.Ehard c) z=1)
variable (P:Config N.val→ActualOldEmittedPhysicalRoleSource432
  (N:=N)(Q:=Q)(E:=E)(K:=K)(Mark:=Mark)(Read:=PriorRead))

/-- Exact original E companion zero on the strictly smaller
rare-profile support. The direct rare decoder is the same physical
noise radius by its literal definition, and
the true complete Eint set determines the one ordered list.
No positivity of E or of the complex Gaussian is required. -/
theorem actualExplicitActualCompanionPlateauJan02(c:Copy)(J:Finset Mark)(z:A.used→ℝ)
    (hr:R.remote c=true)(hv:R.variant c=.companion)
    (hSmall:∀e a,χrare e a≠0→χint e a=1)
    (hJoint:actualExplicitRareJointJan02 A χrare (R.Eint c).toList z≠0):
    (actualOldOccupiedPhysicalGuardedPrior432 A mult R tIn χhard χint margin P z).oldE c J=0:=by
  classical
  have hi:actualOldOccupiedIntProduct432 A χint (R.Eint c) z=1:=by
    unfold actualOldOccupiedIntProduct432
    apply Finset.prod_eq_one
    intro e he
    apply hSmall
    intro hz
    apply hJoint
    unfold actualExplicitRareJointJan02
    rw [Finset.prod_map_toList]
    apply Finset.prod_eq_zero he
    exact hz
  have hm:=margin c z hr (by rw [hi];exact one_ne_zero)
  simp only [actualOldOccupiedPhysicalGuardedPrior432,actualOldOccupiedGuardedPrior432,
    actualOldOccupiedPhysicalGuard432]
  rw [hv]
  exact actualOldOccupiedECompanionPlateau432 _ _ _ _ hm.1 hm.2 hi
end CompanionPlateau

end
end Step17Source.Occupied.Marked
