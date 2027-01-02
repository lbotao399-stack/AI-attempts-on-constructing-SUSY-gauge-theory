import ActualIntrinsicRegionReferenceKeepInclusionJan02
import ActualCorrectedFiniteRegionWordsJan02

/-! Direct finite potential region grammar over the actual
fixed reference path atoms. All structural words within
the true original ad/bare/tail cutoffs are included, before
physical hit/CAR/P4/source membership; the actual local
original region decoder later rechecks exactly those tests.
This avoids any globally witnessed region image and any
comparison of finite enumerator ordinals across regions. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948
noncomputable section
variable {F Seed:Type}[Fintype F][DecidableEq F][DecidableEq Seed]
variable (PS PG:F→F→Type)
variable (sKeep:∀i j,Finset (PS i j))(gKeep:∀i j,Finset (PG i j))
local notation "SQ"=>ActualIntrinsicBareQuadJan02 PS
local notation "GQ"=>ActualIntrinsicNumberQuadJan02 PG
local notation "Slot"=>SignedSlot F

def actualIntrinsicRefBareQuadsJan02:Finset SQ:=by
  classical
  exact (Finset.univ:Finset (Bool×F×F×F)).biUnion (fun a=>
    (sKeep a.2.1 a.2.2.2).image
      (fun p=>⟨(a.1,a.2.1,a.2.2.1),a.2.2.2,p⟩))

def actualIntrinsicRefNumberQuadsJan02:Finset GQ:=by
  classical
  exact (Finset.univ:Finset (F×F)).biUnion
    (fun a=>(gKeep a.1 a.2).image (fun p=>⟨a.1,a.2,p⟩))

theorem actualIntrinsicRefBareQuadMemJan02(q:SQ)
    (h:q.path∈sKeep q.term.2.1 q.mid):
    q∈actualIntrinsicRefBareQuadsJan02 PS sKeep:=by
  classical
  rcases q with ⟨⟨b,i,j⟩,k,p⟩
  unfold actualIntrinsicRefBareQuadsJan02
  exact Finset.mem_biUnion.mpr ⟨(b,i,j,k),Finset.mem_univ _,
    Finset.mem_image.mpr ⟨p,h,rfl⟩⟩

theorem actualIntrinsicRefNumberQuadMemJan02(q:GQ)
    (h:q.path∈gKeep q.create q.remove):
    q∈actualIntrinsicRefNumberQuadsJan02 PG gKeep:=by
  classical
  rcases q with ⟨i,j,p⟩
  unfold actualIntrinsicRefNumberQuadsJan02
  exact Finset.mem_biUnion.mpr ⟨(i,j),Finset.mem_univ _,
    Finset.mem_image.mpr ⟨p,h,rfl⟩⟩

variable {A:Type}
/-- Original exact bounded ordered-word generator, used
on finite actual structural potential records. -/
def actualIntrinsicRefWordsJan02(xs:Finset A)(n:ℕ):Finset (List A):=
  (actualOrderedWordsThroughJan02 xs.toList n).toFinset

theorem actualIntrinsicRefWordsMemJan02(xs:Finset A)(n:ℕ)(w:List A)
    (hl:w.length≤n)(h:∀x∈w,x∈xs):w∈actualIntrinsicRefWordsJan02 xs n:=by
  classical
  unfold actualIntrinsicRefWordsJan02 actualOrderedWordsThroughJan02
  apply List.mem_toFinset.mpr
  apply List.mem_flatMap.mpr
  refine ⟨w.length,by simpa using Nat.lt_succ_iff.mpr hl,?_⟩
  exact (actualOrderedWordsExactMemJan02 xs.toList _ w).mpr
    ⟨rfl,fun x hx=>Finset.mem_toList.mpr (h x hx)⟩

/-- Static possible ad record keeps all actual slots and
branch-tagged step sequence, padded only by a finite
superset. Actual source validity enforces exact recursive
CAR transition and degree+1 slot length. -/
def actualIntrinsicRefAdsJan02(xs:Finset A)(ad:ℕ):
    Finset (ActualIntrinsicAdExpJan02 (F:=F) A):=by
  classical
  exact ((actualIntrinsicRefWordsJan02 (Finset.univ:Finset Slot) (ad+1)).product
    (actualIntrinsicRefWordsJan02 (xs.product (Finset.univ:Finset Bool)) ad)).image
      (fun x=>⟨x.1,x.2⟩)

theorem actualIntrinsicRefAdsMemJan02(xs:Finset A)(ad:ℕ)
    (w:ActualIntrinsicAdExpJan02 (F:=F) A)
    (hslots:w.slots.length≤ad+1)(hsteps:w.steps.length≤ad)
    (h:∀x∈w.steps,x.1∈xs):
    w∈actualIntrinsicRefAdsJan02 (F:=F) xs ad:=by
  classical
  unfold actualIntrinsicRefAdsJan02
  exact Finset.mem_image.mpr ⟨(w.slots,w.steps),Finset.mem_product.mpr
    ⟨actualIntrinsicRefWordsMemJan02 _ _ _ hslots (fun _ _=>Finset.mem_univ _),
      actualIntrinsicRefWordsMemJan02 _ _ _ hsteps
        (fun x hx=>Finset.mem_product.mpr ⟨h x hx,Finset.mem_univ _⟩)⟩,by cases w;rfl⟩

def actualIntrinsicRefDuhamelJan02(xs:Finset A)(ad:ℕ):
    Finset (ActualIntrinsicDuhamelJan02 (F:=F) A):=by
  classical
  exact (xs.product ((Finset.univ:Finset (Slot×Slot)).product
    ((actualIntrinsicRefAdsJan02 (F:=F) xs ad).product
      (actualIntrinsicRefAdsJan02 (F:=F) xs ad)))).image
    (fun x=>⟨x.1,x.2.1.1,x.2.1.2,x.2.2.1,x.2.2.2⟩)

theorem actualIntrinsicRefDuhamelMemJan02(xs:Finset A)(ad:ℕ)
    (w:ActualIntrinsicDuhamelJan02 (F:=F) A)(hδ:w.delta∈xs)
    (hL:w.adL∈actualIntrinsicRefAdsJan02 (F:=F) xs ad)
    (hR:w.adR∈actualIntrinsicRefAdsJan02 (F:=F) xs ad):
    w∈actualIntrinsicRefDuhamelJan02 (F:=F) xs ad:=by
  classical
  unfold actualIntrinsicRefDuhamelJan02
  exact Finset.mem_image.mpr
    ⟨(w.delta,(w.outL,w.outR),(w.adL,w.adR)),
      Finset.mem_product.mpr ⟨hδ,Finset.mem_product.mpr
        ⟨Finset.mem_univ _,Finset.mem_product.mpr ⟨hL,hR⟩⟩⟩,by cases w;rfl⟩

variable (ad bare tail:ℕ)
local notation "Sqs"=>actualIntrinsicRefBareQuadsJan02 PS sKeep
local notation "Gqs"=>actualIntrinsicRefNumberQuadsJan02 PG gKeep
local notation "Label"=>ActualIntrinsicRegionWordJan02 (S:=Seed) PS PG

/-- Full bounded structural potential for one actual raw
owner: actual reference kept primitive paths, original
ad/bare/tail caps and full conjugation raw-slot count.
A local original physical word decoder rechecks exact
CAR/P4/hit and original finite kept paths. This is a
superset of actual local source labels, not their sum. -/
def actualIntrinsicReferencePotentialRegionWordsJan02(owner:Finset Seed):Finset Label:=by
  classical
  exact ((actualIntrinsicRefWordsJan02 (actualIntrinsicRefDuhamelJan02 (F:=F) Sqs ad) bare).product
    ((actualIntrinsicRefWordsJan02 ((Finset.univ:Finset Slot).product
      (actualIntrinsicRefAdsJan02 (F:=F) Gqs ad)) (2*bare)).product
      (actualIntrinsicRefWordsJan02 (actualIntrinsicRefDuhamelJan02 (F:=F) Gqs ad) tail))).image
    (fun x=>⟨owner,x.1,x.2.1,x.2.2⟩)

theorem actualIntrinsicReferencePotentialRegionMemJan02
    (w:Label)(hb:w.bare.length≤bare)(hc:w.conjugation.length≤2*bare)(ht:w.numberTail.length≤tail)
    (hB:∀x∈w.bare,x∈actualIntrinsicRefDuhamelJan02 (F:=F) Sqs ad)
    (hC:∀x∈w.conjugation,x.2∈actualIntrinsicRefAdsJan02 (F:=F) Gqs ad)
    (hT:∀x∈w.numberTail,x∈actualIntrinsicRefDuhamelJan02 (F:=F) Gqs ad):
    w∈actualIntrinsicReferencePotentialRegionWordsJan02 PS PG sKeep gKeep ad bare tail w.owner:=by
  classical
  unfold actualIntrinsicReferencePotentialRegionWordsJan02
  exact Finset.mem_image.mpr ⟨(w.bare,w.conjugation,w.numberTail),
    Finset.mem_product.mpr ⟨actualIntrinsicRefWordsMemJan02 _ _ _ hb hB,
      Finset.mem_product.mpr ⟨actualIntrinsicRefWordsMemJan02 _ _ _ hc
        (fun x hx=>Finset.mem_product.mpr ⟨Finset.mem_univ _,hC x hx⟩),
        actualIntrinsicRefWordsMemJan02 _ _ _ ht hT⟩⟩,by cases w;rfl⟩

end
end Step17Source.Occupied.Marked
