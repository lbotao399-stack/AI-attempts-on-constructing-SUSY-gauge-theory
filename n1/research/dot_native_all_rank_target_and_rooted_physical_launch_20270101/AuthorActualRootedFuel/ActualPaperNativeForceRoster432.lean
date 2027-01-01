import ActualPaperNativeRootedForceBudget432
import ActualOldRootedPacketProducts432
namespace Paper
open YM YM.RG YM.Lattice YM.WilsonStartup YM.Ac
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 700000
variable {n:Side}
abbrev ActualNativePacketRoster432(b:BudgetPoint)(D:Support n):= {I:Support n//I∈parts b D}
abbrev ActualNativePacketRoots432(b:BudgetPoint)(D:Support n)(I:ActualNativePacketRoster432 b D):=
  {x:Site n//x∈region b I.val}
instance (b:BudgetPoint)(D:Support n)(I:ActualNativePacketRoster432 b D):Nonempty (ActualNativePacketRoots432 b D I):=by
  obtain ⟨x,hx⟩:=(Ac.lives (pad b) D I.property).2.1
  exact ⟨⟨x,subset_region b I.val hx⟩⟩
def actualPaperNativeForceLift432(b:BudgetPoint)(D:Support n)
    (a:Sigma (ActualNativePacketRoots432 b D)):ActualNativeStartupForce432 n:=
  ⟨(⟨(a.2.val,region b a.1.val),a.2.property⟩,a.1.val),
    (Ac.lives (pad b) D a.1.property).2.1,subset_region b a.1.val⟩
theorem actualPaperNativeForceLiftInj432(b:BudgetPoint)(D:Support n):
    Function.Injective (actualPaperNativeForceLift432 b D):=by
  intro a c h
  have hi:a.1=c.1:=Subtype.ext (congrArg (fun i:ActualNativeStartupForce432 n=>i.val.2) h)
  rcases a with ⟨I,x⟩;rcases c with ⟨J,y⟩
  dsimp only at hi
  subst J
  have hx:x=y:=Subtype.ext (congrArg (fun i:ActualNativeStartupForce432 n=>i.val.1.val.1) h)
  subst y
  rfl
/-- Literal physical rooted force roster: exact flag cover, disjoint true
supports, and actual connected 2B inventory components. -/
def actualPaperNativeForceRosterOK432(b:BudgetPoint)(D:Support n)(S:Finset (ActualNativeStartupForce432 n)):Prop:=
  S.biUnion (fun i=>i.val.2)=D ∧
  Set.PairwiseDisjoint (S:Set (ActualNativeStartupForce432 n)) (fun i=>i.val.1.val.2) ∧
  ∀i∈S,Spark (pad b) i.val.2 ∧ i.val.1.val.2=region b i.val.2
/-- Complete exact classification of actual physical rooted records by
one root per original packet, using original Ac.separates/coverage. -/
theorem actualPaperNativeForceRosterEquiv432(b:BudgetPoint)(D:Support n)(S:Finset (ActualNativeStartupForce432 n)):
    actualPaperNativeForceRosterOK432 b D S ↔
      S∈Finset.univ.image (ActualOldRootedPacketProducts.labels (ActualNativePacketRoots432 b D)
          (actualPaperNativeForceLift432 b D)):=by
  classical
  constructor
  · rintro ⟨hCover,hDisj,hReal⟩
    let Iset:=S.image (fun i=>i.val.2)
    have hSpark(I:Support n)(hI:I∈Iset):Spark (pad b) I:=by
      obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hI
      exact (hReal j hj).1
    have hD:Set.PairwiseDisjoint (Iset:Set (Support n)) (region b):=by
      intro I hI J hJ hne
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hI
      obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hJ
      change Disjoint (region b i.val.2) (region b j.val.2)
      rw [←(hReal i hi).2,←(hReal j hj).2]
      exact hDisj hi hj (ne_of_apply_ne (fun k:ActualNativeStartupForce432 n=>k.val.2) hne)
    have hP:=Ac.separates (pad b) Iset hSpark hD
    have hUnion:Iset.biUnion id=D:=by unfold Iset;rw [Finset.image_biUnion];exact hCover
    rw [hUnion] at hP
    have hex(I:ActualNativePacketRoster432 b D):∃i∈S,i.val.2=I.val:=by
      apply Finset.mem_image.mp
      change I.val∈Iset
      rw [←hP];exact I.property
    let pick(I:ActualNativePacketRoster432 b D):ActualNativeStartupForce432 n:=(hex I).choose
    have hpick(I:ActualNativePacketRoster432 b D):(pick I)∈S∧(pick I).val.2=I.val:=(hex I).choose_spec
    let f(I:ActualNativePacketRoster432 b D):ActualNativePacketRoots432 b D I:=
      ⟨(pick I).val.1.val.1,by
        rw [←(hpick I).2,←(hReal (pick I) (hpick I).1).2]
        exact (pick I).val.1.property⟩
    have hl(I:ActualNativePacketRoster432 b D):actualPaperNativeForceLift432 b D ⟨I,f I⟩=pick I:=by
      apply Subtype.ext
      apply Prod.ext
      · apply Subtype.ext
        exact Prod.ext rfl (by
          change region b I.val=(pick I).val.1.val.2
          rw [←(hpick I).2,←(hReal (pick I) (hpick I).1).2])
      · exact (hpick I).2.symm
    apply Finset.mem_image.mpr
    refine ⟨f,Finset.mem_univ _,?_⟩
    ext j
    constructor
    · intro hj
      obtain ⟨I,_,rfl⟩:=Finset.mem_image.mp hj
      rw [hl];exact (hpick I).1
    · intro hj
      have hi:j.val.2∈Iset:=Finset.mem_image_of_mem _ hj
      let I:ActualNativePacketRoster432 b D:=⟨j.val.2,by change j.val.2∈Parts (pad b) D;rw [hP];exact hi⟩
      have hjp:j=pick I:=by
        by_contra hn
        have hd:=hDisj hj (hpick I).1 hn
        change Disjoint j.val.1.val.2 (pick I).val.1.val.2 at hd
        rw [(hReal j hj).2,(hReal (pick I) (hpick I).1).2,(hpick I).2] at hd
        exact Finset.disjoint_left.mp hd ((subset_region b j.val.2) (j.property.1.choose_spec))
          ((subset_region b j.val.2) (j.property.1.choose_spec))
      exact Finset.mem_image.mpr ⟨I,Finset.mem_univ _,(hl I).trans hjp.symm⟩
  · intro h
    obtain ⟨f,_,rfl⟩:=Finset.mem_image.mp h
    unfold actualPaperNativeForceRosterOK432 ActualOldRootedPacketProducts.labels
    refine ⟨?_,?_,?_⟩
    · ext x
      rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨j,hj,hx⟩
        obtain ⟨I,_,rfl⟩:=Finset.mem_image.mp hj
        exact (Ac.lives (pad b) D I.property).1 hx
      · intro hx
        obtain ⟨I,hI,hxI⟩:=Finset.mem_biUnion.mp (show x∈(parts b D).biUnion id by change x∈(Parts (pad b) D).biUnion id;rw [Ac.reconstruct];exact hx)
        let J:ActualNativePacketRoster432 b D:=⟨I,hI⟩
        exact ⟨actualPaperNativeForceLift432 b D ⟨J,f J⟩,Finset.mem_image_of_mem _ (Finset.mem_univ _),hxI⟩
    · intro i hi j hj hne
      obtain ⟨I,_,rfl⟩:=Finset.mem_image.mp hi
      obtain ⟨J,_,rfl⟩:=Finset.mem_image.mp hj
      have hIJ:I.val≠J.val:=fun h=>hne (by have H:I=J:=Subtype.ext h;subst J;rfl)
      exact Ac.separate (pad b) D I.property J.property hIJ
    · intro i hi
      obtain ⟨I,_,rfl⟩:=Finset.mem_image.mp hi
      exact ⟨(Ac.lives (pad b) D I.property).2,rfl⟩
end
end Paper
#print axioms Paper.actualPaperNativeForceLiftInj432
#print axioms Paper.actualPaperNativeForceRosterEquiv432
