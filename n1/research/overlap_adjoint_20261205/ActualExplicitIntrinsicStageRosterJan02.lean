import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Exact finite original chronology slice indices and intrinsic
local image union. A slice is the actual complete compiler's
projection from its own admitted global source. No outside
selection index is a label of the intrinsic union. Native
replay of this finite receiver is separate from the full
actual physical source instantiation. -/
namespace Step17Source.Occupied.IntrinsicStageJan02
open scoped BigOperators
noncomputable section
variable {Ex K O Label:Type}[Fintype Ex][DecidableEq Ex][DecidableEq K][DecidableEq O]

/-- Fixed enumeration of the actual FULL finite physical
cutoff key roster, before intersecting any primary/selection
source. No rank is derived from outside completion order. -/
def actualPhysicalRank {Key:Type}(R:Finset Key)[DecidableEq Key](k:Key):ℕ:=
  if h:k∈R then ((Fintype.equivFin (R : Type)) ⟨k,h⟩).val else R.card

theorem actualPhysicalRankInjOn {Key:Type}(R:Finset Key)[DecidableEq Key]:
    Set.InjOn (actualPhysicalRank R) (↑R:Set Key):=by
  intro k hk l hl h
  unfold actualPhysicalRank at h
  rw [dif_pos hk,dif_pos hl] at h
  exact congrArg Subtype.val ((Fintype.equivFin (R : Type)).injective (Fin.ext h))

/-- Full physical stage cutoff roster before primary selection.
All possible nonempty raw-owner sets of chosen typed seed labels
are a finite structural superset; mandatory owner membership is
tested by the actual H500 selected graph, not by this superset.
The other labels are the actual prior K roster, finite optional
physical ticket presentations and numbered exponent cut. -/
def actualPhysicalCutoffRoster {Seed Ticket:Type}[Fintype Seed][DecidableEq Seed]
    [DecidableEq Ticket](cut:Ex→ℕ)(Kall:Finset K)(Tall:Finset Ticket):
    Finset (Finset Seed ⊕ (K⊕(Option Ticket⊕(Ex×ℕ)))):=by
  classical
  exact (((Finset.univ:Finset Seed).powerset.filter Finset.Nonempty).image Sum.inl)∪
    (Kall.image (fun k=>.inr (.inl k)))∪
    (Tall.image (fun q=>.inr (.inr (.inl (some q)))))∪
    (Finset.univ.biUnion (fun e:Ex=>(Finset.range (cut e)).image
      (fun i=>.inr (.inr (.inr (e,i))))))

theorem actualPhysicalCutoffOwnerMem {Seed Ticket:Type}[Fintype Seed][DecidableEq Seed]
    [DecidableEq Ticket](cut:Ex→ℕ)(Kall:Finset K)(Tall:Finset Ticket)
    (s:Finset Seed)(h:s.Nonempty):
    (.inl s:Finset Seed ⊕ (K⊕(Option Ticket⊕(Ex×ℕ))))∈
      actualPhysicalCutoffRoster cut Kall Tall:=by
  classical
  unfold actualPhysicalCutoffRoster
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),h⟩,rfl⟩)))

theorem actualPhysicalCutoffCopyMem {Seed Ticket:Type}[Fintype Seed][DecidableEq Seed]
    [DecidableEq Ticket](cut:Ex→ℕ)(Kall:Finset K)(Tall:Finset Ticket)
    (e:Ex)(i:ℕ)(hi:i<cut e):
    (.inr (.inr (.inr (e,i))):Finset Seed ⊕ (K⊕(Option Ticket⊕(Ex×ℕ))))∈
      actualPhysicalCutoffRoster cut Kall Tall:=by
  classical
  unfold actualPhysicalCutoffRoster
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨e,Finset.mem_univ _,Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩⟩)

/-- Literal finite original exponential multiplicity truncation
and the original incoming K/current optional subset choices.
No new factorial, post label or global completion factor. -/
def ActualStageChoice (cut:Ex→ℕ)(Kall:Finset K)(Oall:Finset O):Type:=
  (∀e:Ex,Fin (cut e+1)) × {s:Finset K//s⊆Kall} × {s:Finset O//s⊆Oall}

instance actualStageChoiceFinite(cut:Ex→ℕ)(Kall:Finset K)(Oall:Finset O):
    Fintype (ActualStageChoice cut Kall Oall):=by
  classical
  letI:Fintype {s:Finset K//s⊆Kall}:=
    Fintype.ofEquiv (Kall.powerset : Type) {
      toFun:=fun s=>⟨s.val,Finset.mem_powerset.mp s.property⟩
      invFun:=fun s=>⟨s.val,Finset.mem_powerset.mpr s.property⟩
      left_inv:=fun _=>rfl,right_inv:=fun _=>rfl }
  letI:Fintype {s:Finset O//s⊆Oall}:=
    Fintype.ofEquiv (Oall.powerset : Type) {
      toFun:=fun s=>⟨s.val,Finset.mem_powerset.mp s.property⟩
      invFun:=fun s=>⟨s.val,Finset.mem_powerset.mpr s.property⟩
      left_inv:=fun _=>rfl,right_inv:=fun _=>rfl }
  unfold ActualStageChoice
  infer_instance

def actualStageMult{cut:Ex→ℕ}{Kall:Finset K}{Oall:Finset O}
    (s:ActualStageChoice cut Kall Oall)(e:Ex):ℕ:=(s.1 e).val

theorem actualStageMultBound{cut:Ex→ℕ}{Kall:Finset K}{Oall:Finset O}
    (s:ActualStageChoice cut Kall Oall)(e:Ex):
    actualStageMult s e≤cut e:=Nat.lt_succ_iff.mp (s.1 e).isLt

def actualStageChoiceMake(cut:Ex→ℕ)(Kall:Finset K)(Oall:Finset O)
    (m:Ex→ℕ)(hm:∀e,m e≤cut e)(ks:Finset K)(hs:ks⊆Kall)
    (os:Finset O)(ho:os⊆Oall):ActualStageChoice cut Kall Oall:=
  (fun e=>⟨m e,Nat.lt_succ_iff.mpr (hm e)⟩,⟨ks,hs⟩,⟨os,ho⟩)

theorem actualStageChoiceUnique{cut:Ex→ℕ}{Kall:Finset K}{Oall:Finset O}
    (s s':ActualStageChoice cut Kall Oall)
    (hm:∀e,actualStageMult s e=actualStageMult s' e)
    (hk:s.2.1.val=s'.2.1.val)(ho:s.2.2.val=s'.2.2.val):s=s':=by
  apply Prod.ext
  · funext e;exact Fin.ext (hm e)
  · exact Prod.ext (Subtype.ext hk) (Subtype.ext ho)

/-- Collect the actual intrinsic image of every finite slice.
The primary source eligibility is already evaluated in each
actual slice (not a global physical numerical nonzero test).
The union includes an intrinsic label at most once. -/
def actualStageIntrinsicUnion(cut:Ex→ℕ)(Kall:Finset K)(Oall:Finset O)
    [DecidableEq Label](slice:ActualStageChoice cut Kall Oall→Finset Label):
    Finset Label:=by
  classical
  exact Finset.univ.biUnion slice

theorem actualStageIntrinsicUnionMem(cut:Ex→ℕ)(Kall:Finset K)(Oall:Finset O)
    [DecidableEq Label](slice:ActualStageChoice cut Kall Oall→Finset Label)(l:Label):
    l∈actualStageIntrinsicUnion cut Kall Oall slice↔∃s,l∈slice s:=by
  classical
  simp [actualStageIntrinsicUnion]

/-- Same intrinsic label on two complete outside selections is
a single physical source, by the separately proved same-law
numerical replay. Choose its actual witness once. -/
def actualStageIntrinsicWitness(cut:Ex→ℕ)(Kall:Finset K)(Oall:Finset O)
    [DecidableEq Label](slice:ActualStageChoice cut Kall Oall→Finset Label)
    (l:actualStageIntrinsicUnion cut Kall Oall slice):ActualStageChoice cut Kall Oall:=
  Classical.choose ((actualStageIntrinsicUnionMem cut Kall Oall slice l.val).mp l.property)

theorem actualStageIntrinsicWitnessMem(cut:Ex→ℕ)(Kall:Finset K)(Oall:Finset O)
    [DecidableEq Label](slice:ActualStageChoice cut Kall Oall→Finset Label)
    (l:actualStageIntrinsicUnion cut Kall Oall slice):
    l.val∈slice (actualStageIntrinsicWitness cut Kall Oall slice l):=
  Classical.choose_spec ((actualStageIntrinsicUnionMem cut Kall Oall slice l.val).mp l.property)

def actualStageIntrinsicValue{V:Type}(cut:Ex→ℕ)(Kall:Finset K)(Oall:Finset O)
    [DecidableEq Label](slice:ActualStageChoice cut Kall Oall→Finset Label)
    (val:∀s,(slice s : Type)→V)
    (l:actualStageIntrinsicUnion cut Kall Oall slice):V:=
  val (actualStageIntrinsicWitness cut Kall Oall slice l)
    ⟨l.val,actualStageIntrinsicWitnessMem cut Kall Oall slice l⟩

theorem actualStageIntrinsicValueReplay{V:Type}(cut:Ex→ℕ)(Kall:Finset K)(Oall:Finset O)
    [DecidableEq Label](slice:ActualStageChoice cut Kall Oall→Finset Label)
    (val:∀s,(slice s : Type)→V)
    (h:∀s t (a:slice s)(b:slice t),a.val=b.val→val s a=val t b)
    (s:ActualStageChoice cut Kall Oall)(a:slice s):
    actualStageIntrinsicValue cut Kall Oall slice val
      ⟨a.val,(actualStageIntrinsicUnionMem cut Kall Oall slice a.val).mpr ⟨s,a.property⟩⟩=
      val s a:=by
  unfold actualStageIntrinsicValue
  exact h _ _ _ _ rfl

/-- Rooted positive sum is over physical intrinsic labels only;
the ambient primary/optional completion never gives a
multiplicity. A true positive local majorant may discard
compatibility later, not reconstruct missing labels here. -/
def actualStageRootedIntrinsicRoster(cut:Ex→ℕ)(Kall:Finset K)(Oall:Finset O)
    [DecidableEq Label](slice:ActualStageChoice cut Kall Oall→Finset Label)
    (hits:Label→Prop)[DecidablePred hits]:Finset Label:=
  (actualStageIntrinsicUnion cut Kall Oall slice).filter hits

theorem actualStageRootedIntrinsicMem(cut:Ex→ℕ)(Kall:Finset K)(Oall:Finset O)
    [DecidableEq Label](slice:ActualStageChoice cut Kall Oall→Finset Label)
    (hits:Label→Prop)[DecidablePred hits](l:Label):
    l∈actualStageRootedIntrinsicRoster cut Kall Oall slice hits↔
      hits l∧∃s,l∈slice s:=by
  rw [actualStageRootedIntrinsicRoster,Finset.mem_filter,actualStageIntrinsicUnionMem]
  exact and_comm

end
end Step17Source.Occupied.IntrinsicStageJan02
