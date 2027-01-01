import ActualOccupiedIncomingRegularCopies432
import ActualLemma11SameLawComponentFactor432
import Mathlib.Data.List.OfFn

/-! Literal first-gas graph → numbered old occurrence roster used by
OriginalActualSelectedNonlinearRoster851. Every member is an actual
selected B/K/optional/incoming E copy key; all actual projected reads
are retained. The numbering is an enumeration of this exact finite
component, not a new collection of physical occurrences. The CAR
word order still comes separately from the actual W/send record.
Source only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators

variable {E Seed K Optional Label : Type}[Fintype E][DecidableEq E]
  [DecidableEq Seed][DecidableEq K][DecidableEq Optional][DecidableEq Label]
variable (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
variable (mult:E→ℕ)
variable (Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional)
local notation "S" => OccupiedS mult Bset Kset O
local notation "Key" => OccupiedKey mult Bset Kset O
variable (D : OccupiedKey mult Bset Kset O → ActualOutputDecoratedRead N M)
local notation "Comp" => OccupiedComp N M L cutN mult Bset Kset O D
variable (c : OccupiedComp N M L cutN mult Bset Kset O D)

abbrev ActualOldComponentPosition:=Fin c.1.card

omit [DecidableEq Label] in
/-- Bijection with ALL members of the actual finite component. -/
def actualOldComponentPositionEquiv : c.1 ≃ ActualOldComponentPosition N M L cutN mult Bset Kset O D c :=
  (Fintype.equivFin c.1).trans (finCongr (Fintype.card_coe c.1))

def actualOldComponentKey (i:ActualOldComponentPosition N M L cutN mult Bset Kset O D c):Key:=
  ((actualOldComponentPositionEquiv N M L cutN mult Bset Kset O D c).symm i).1

theorem actualOldComponentKey_mem
    (i:ActualOldComponentPosition N M L cutN mult Bset Kset O D c):
    actualOldComponentKey N M L cutN mult Bset Kset O D c i∈c.1:=
  ((actualOldComponentPositionEquiv N M L cutN mult Bset Kset O D c).symm i).2

theorem actualOldComponentKey_injective:
    Function.Injective (actualOldComponentKey N M L cutN mult Bset Kset O D c):=by
  intro i j h
  apply (actualOldComponentPositionEquiv N M L cutN mult Bset Kset O D c).symm.injective
  exact Subtype.ext h

theorem actualOldComponentKey_complete (v:Key)(hv:v∈c.1):
    ∃i,actualOldComponentKey N M L cutN mult Bset Kset O D c i=v:=
  ⟨actualOldComponentPositionEquiv N M L cutN mult Bset Kset O D c ⟨v,hv⟩,by
    simp [actualOldComponentKey]⟩

/-- Same stable physical key in the global selected bank has one
number. The local list is exhaustive and injective. -/
def actualOldOccurrenceNumber (i:ActualOldComponentPosition N M L cutN mult Bset Kset O D c):ℕ:=
  (Fintype.equivFin Key (actualOldComponentKey N M L cutN mult Bset Kset O D c i)).val

theorem actualOldOccurrenceNumber_injective:
    Function.Injective (actualOldOccurrenceNumber N M L cutN mult Bset Kset O D c):=by
  intro i j h
  apply actualOldComponentKey_injective N M L cutN mult Bset Kset O D c
  apply (Fintype.equivFin Key).injective
  exact Fin.ext h

def actualOldOccurrenceIDs :List ℕ:=
  List.ofFn (actualOldOccurrenceNumber N M L cutN mult Bset Kset O D c)

theorem actualOldOccurrenceIDs_length:
    (actualOldOccurrenceIDs N M L cutN mult Bset Kset O D c).length=c.1.card:=by
  simp [actualOldOccurrenceIDs]

theorem actualOldOccurrenceIDs_nodup:
    (actualOldOccurrenceIDs N M L cutN mult Bset Kset O D c).Nodup:=by
  rw [actualOldOccurrenceIDs,List.nodup_ofFn]
  exact actualOldOccurrenceNumber_injective N M L cutN mult Bset Kset O D c

def actualOldOccurrenceReads (i:ActualOldComponentPosition N M L cutN mult Bset Kset O D c):
    Finset (NativeSite M.val):=
  projectedDecoratedSupport N M L cutN (D (actualOldComponentKey N M L cutN mult Bset Kset O D c i))

theorem actualOldOccurrenceReads_sub
    (i:ActualOldComponentPosition N M L cutN mult Bset Kset O D c):
    actualOldOccurrenceReads N M L cutN mult Bset Kset O D c i⊆
      actualSelectedGasComponentSupport N M L cutN S D c.1:=by
  intro x hx
  unfold actualSelectedGasComponentSupport
  exact Finset.mem_biUnion.mpr
    ⟨actualOldComponentKey N M L cutN mult Bset Kset O D c i,
      actualOldComponentKey_mem N M L cutN mult Bset Kset O D c i,hx⟩

/-- True regular exponent groups: exactly the positions whose
original actual key is the numbered copy of this literal E label,
not optional branch answers or output log copies. -/
def actualOldExponentialPositions (e:E):
    Finset (ActualOldComponentPosition N M L cutN mult Bset Kset O D c):=
  Finset.univ.filter fun i=>∃ j:Fin (mult e),
    actualOldComponentKey N M L cutN mult Bset Kset O D c i=
      actualIncomingCopyKey mult Bset Kset O e j

theorem actualOldExponentialPositions_disjoint (e f:E)(h:e≠f):
    Disjoint (actualOldExponentialPositions N M L cutN mult Bset Kset O D c e)
      (actualOldExponentialPositions N M L cutN mult Bset Kset O D c f):=by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨a,ha⟩:∃a:Fin (mult e),_ :=(Finset.mem_filter.mp hi).2
  obtain ⟨b,hb⟩:∃b:Fin (mult f),_ :=(Finset.mem_filter.mp hj).2
  have hh:=congrArg Subtype.val (ha.symm.trans hb)
  simp only [actualIncomingCopyKey,Sum.inr.injEq,Sigma.mk.injEq] at hh
  exact h hh.1

/-- The old copy-position count is exactly the existing actual
component count (hence one physical multiplicity factorial).
No proof by simply identifying different local quotient universes. -/
def actualOldExponentialCopyEquiv (e:E):
    actualOldExponentialPositions N M L cutN mult Bset Kset O D c e ≃
      {j:Fin (mult e)//actualPhysicalComponentOf N M L cutN S D
        (actualIncomingCopyKey mult Bset Kset O e j)=c}:=by
  classical
  let forward:∀i:actualOldExponentialPositions N M L cutN mult Bset Kset O D c e,
      {j:Fin (mult e)//actualPhysicalComponentOf N M L cutN S D
        (actualIncomingCopyKey mult Bset Kset O e j)=c}:=fun i=>
    let h:∃j:Fin (mult e),actualOldComponentKey N M L cutN mult Bset Kset O D c i.1=
      actualIncomingCopyKey mult Bset Kset O e j:=(Finset.mem_filter.mp i.2).2
    ⟨Classical.choose h,by
      rw [←Classical.choose_spec h]
      exact actualVertexMemberComponent N M L cutN S D c _
        (actualOldComponentKey_mem N M L cutN mult Bset Kset O D c i.1)⟩
  let backward:∀j:{j:Fin (mult e)//actualPhysicalComponentOf N M L cutN S D
        (actualIncomingCopyKey mult Bset Kset O e j)=c},
      actualOldExponentialPositions N M L cutN mult Bset Kset O D c e:=fun j=>
    let key:=actualIncomingCopyKey mult Bset Kset O e j.1
    have hk:key∈c.1:=by
      rw [←j.2]
      exact (actualSelectedGasComponent_mem N M L cutN S D key key).mpr
        (SimpleGraph.Reachable.refl _)
    let i:=actualOldComponentPositionEquiv N M L cutN mult Bset Kset O D c ⟨key,hk⟩
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.1,by simp [i,key,actualOldComponentKey]⟩⟩
  refine ⟨forward,backward,?_,?_⟩
  · intro i
    apply Subtype.ext
    apply actualOldComponentKey_injective N M L cutN mult Bset Kset O D c
    dsimp only [backward,forward,actualOldComponentKey]
    rw [Equiv.symm_apply_apply]
    exact (Classical.choose_spec (Finset.mem_filter.mp i.2).2).symm
  · intro j
    apply Subtype.ext
    have hkey:actualIncomingCopyKey mult Bset Kset O e (forward (backward j)).1=
        actualIncomingCopyKey mult Bset Kset O e j.1:=by
      dsimp only [forward,backward]
      rw [← Classical.choose_spec (Finset.mem_filter.mp (backward j).2).2]
      simp [backward,actualOldComponentKey]
    have hh:=congrArg Subtype.val hkey
    simpa [actualIncomingCopyKey] using hh

theorem actualOldExponentialCard (e:E):
    (actualOldExponentialPositions N M L cutN mult Bset Kset O D c e).card=
      actualIncomingCountAt N M L cutN mult Bset Kset O D e c:=by
  classical
  have hh:=Fintype.card_congr (actualOldExponentialCopyEquiv N M L cutN mult Bset Kset O D c e)
  rw [Fintype.card_coe,Fintype.card_subtype] at hh
  unfold actualIncomingCountAt
  convert hh

/-- Cast to the precise Fin domain of oldOccurrenceIDs in the
original actual selected term record. -/
def actualOldReceiptPosition:
    ActualOldComponentPosition N M L cutN mult Bset Kset O D c ≃
       Fin (actualOldOccurrenceIDs N M L cutN mult Bset Kset O D c).length:=
  finCongr (actualOldOccurrenceIDs_length N M L cutN mult Bset Kset O D c).symm

def actualOldReceiptRead
    (i:Fin (actualOldOccurrenceIDs N M L cutN mult Bset Kset O D c).length):
    Finset (NativeSite M.val):=
  actualOldOccurrenceReads N M L cutN mult Bset Kset O D c
    ((actualOldReceiptPosition N M L cutN mult Bset Kset O D c).symm i)

def actualFirstExponentGroup (e:E):
    Finset (Fin (actualOldOccurrenceIDs N M L cutN mult Bset Kset O D c).length):=
  (actualOldExponentialPositions N M L cutN mult Bset Kset O D c e).map
    (actualOldReceiptPosition N M L cutN mult Bset Kset O D c).toEmbedding

theorem actualFirstExponentGroup_card (e:E):
    (actualFirstExponentGroup N M L cutN mult Bset Kset O D c e).card=
      actualIncomingCountAt N M L cutN mult Bset Kset O D e c:=by
  rw [actualFirstExponentGroup,Finset.card_map]
  exact actualOldExponentialCard N M L cutN mult Bset Kset O D c e

def actualFirstExponentialGroups :
    List (Finset (Fin (actualOldOccurrenceIDs N M L cutN mult Bset Kset O D c).length)):=
  List.ofFn fun i:Fin (Fintype.card E)=>actualFirstExponentGroup N M L cutN mult Bset Kset O D c
    ((Fintype.equivFin E).symm i)

theorem actualFirstExponentialGroups_disjoint:
    (actualFirstExponentialGroups N M L cutN mult Bset Kset O D c).Pairwise Disjoint:=by
  rw [actualFirstExponentialGroups,List.pairwise_iff_get]
  intro i j hij
  simp only [List.get_ofFn]
  unfold actualFirstExponentGroup
  rw [Finset.disjoint_map]
  apply actualOldExponentialPositions_disjoint
  exact fun h=>ne_of_lt hij (Fin.cast_injective _ ((Fintype.equivFin E).symm.injective h))

/-- One actual first incidence factorial per literal E, at the
physical component where all its copies belong. -/
theorem actualFirstExponentialGroups_factorial:
    ((actualFirstExponentialGroups N M L cutN mult Bset Kset O D c).map
      (fun g=>(g.card.factorial:ℂ)⁻¹)).prod =
    ∏e:E,( (actualIncomingCountAt N M L cutN mult Bset Kset O D e c).factorial:ℂ)⁻¹:=by
  unfold actualFirstExponentialGroups
  rw [List.map_ofFn,List.prod_ofFn]
  simp only [Function.comp_apply, actualFirstExponentGroup_card]
  exact Fintype.prod_equiv (Fintype.equivFin E).symm _ _ (fun _=>rfl)

/- External subsets are existing previous-stage entry/physical
mark assignments. We select exactly the component members with
nonempty labels, rather than equating mark count with label count. -/
variable (labels : OccupiedKey mult Bset Kset O → Finset Label)

def actualOldMarkedPositions:
    Finset (ActualOldComponentPosition N M L cutN mult Bset Kset O D c):=
  Finset.univ.filter fun i=>(labels (actualOldComponentKey N M L cutN mult Bset Kset O D c i)).Nonempty

def actualOldMarkedPositionEquiv:
    actualOldMarkedPositions N M L cutN mult Bset Kset O D c labels ≃
      Fin (actualOldMarkedPositions N M L cutN mult Bset Kset O D c labels).card:=
  (Fintype.equivFin _).trans (finCongr (Fintype.card_coe _))

def actualOldMarkedOccurrence:
    Fin (actualOldMarkedPositions N M L cutN mult Bset Kset O D c labels).card ↪
      ActualOldComponentPosition N M L cutN mult Bset Kset O D c where
  toFun i:=((actualOldMarkedPositionEquiv N M L cutN mult Bset Kset O D c labels).symm i).1
  inj' := by
    intro i j h
    apply (actualOldMarkedPositionEquiv N M L cutN mult Bset Kset O D c labels).symm.injective
    exact Subtype.ext h

def actualOldMarkedInput :List (Finset Label):=
  List.ofFn fun i=>labels (actualOldComponentKey N M L cutN mult Bset Kset O D c
    (actualOldMarkedOccurrence N M L cutN mult Bset Kset O D c labels i))

omit [DecidableEq Label] in
theorem actualOldMarkedInput_length:
    (actualOldMarkedInput N M L cutN mult Bset Kset O D c labels).length=
      (actualOldMarkedPositions N M L cutN mult Bset Kset O D c labels).card:=by
  simp [actualOldMarkedInput]

omit [DecidableEq Label] in
theorem actualOldMarkedInput_nonempty:
    ∀I∈actualOldMarkedInput N M L cutN mult Bset Kset O D c labels,I.Nonempty:=by
  intro I hI
  rw [actualOldMarkedInput,List.mem_ofFn] at hI
  rcases hI with ⟨i,rfl⟩
  exact (Finset.mem_filter.mp
    ((actualOldMarkedPositionEquiv N M L cutN mult Bset Kset O D c labels).symm i).2).2

omit [DecidableEq Label] in
/-- Exact external square-zero legality is imposed on the actual
selected occurrences before Wick and before later products. This
proves the corresponding marked list legality, without assuming
one external label per occurrence. -/
theorem actualOldMarkedInput_pairwise
    (hLegal:∀i j:ActualOldComponentPosition N M L cutN mult Bset Kset O D c,i≠j→
      Disjoint (labels (actualOldComponentKey N M L cutN mult Bset Kset O D c i))
               (labels (actualOldComponentKey N M L cutN mult Bset Kset O D c j))):
    (actualOldMarkedInput N M L cutN mult Bset Kset O D c labels).Pairwise Disjoint:=by
  rw [actualOldMarkedInput,List.pairwise_iff_get]
  intro i j hij
  simp only [List.get_ofFn]
  apply hLegal
  intro h
  exact (ne_of_lt hij) (Fin.cast_injective _ ((actualOldMarkedOccurrence N M L cutN mult Bset Kset O D c labels).injective h))

/-- The actual marked occurrence index, in the exact receipt's
Fin domains. This can be inserted in the original source record
without a new marked-input list or arbitrary embedding. -/
def actualOldReceiptMarkedOccurrence:
    Fin (actualOldMarkedInput N M L cutN mult Bset Kset O D c labels).length ↪
      Fin (actualOldOccurrenceIDs N M L cutN mult Bset Kset O D c).length:=
  ((finCongr (actualOldMarkedInput_length N M L cutN mult Bset Kset O D c labels)).toEmbedding.trans
    (actualOldMarkedOccurrence N M L cutN mult Bset Kset O D c labels)).trans
      (actualOldReceiptPosition N M L cutN mult Bset Kset O D c).toEmbedding

end Step17Source.Occupied.HardTwo
