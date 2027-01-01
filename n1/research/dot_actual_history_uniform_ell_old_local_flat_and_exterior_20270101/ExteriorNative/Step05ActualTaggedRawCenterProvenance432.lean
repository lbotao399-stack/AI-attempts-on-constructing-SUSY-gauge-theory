import Step05ActualRawWholeCenteredRoster432

/-! Index-preserving version of the original raw whole centering
roster. Contact deletion keeps the original physical slot position;
forget numerical labels yields the native exact vector roster. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open CliffordAlgebra
variable {I V:Type*}[AddCommGroup V][Module ℂ V]

structure ActualTaggedRawContract432 (I:Type*) where
  scalar:ℂ
  survivors:List I
  removed:I

def actualTaggedRawContract432 (v:I→V)(d:Module.Dual ℂ V):
    List I→List (ActualTaggedRawContract432 I)
  | []=>[]
  | i::l=>⟨d (v i),l,i⟩::(actualTaggedRawContract432 v d l).map
      (fun t=>⟨-t.scalar,i::t.survivors,t.removed⟩)

def actualTaggedRawContractForget432 (v:I→V)(t:ActualTaggedRawContract432 I):
    ActualRawCenterWordTerm432 V:=(t.scalar,t.survivors.map v)

theorem actualTaggedRawContractForgetExact432 (v:I→V)(d:Module.Dual ℂ V)(l:List I):
    (actualTaggedRawContract432 v d l).map (actualTaggedRawContractForget432 v)=
      actualRawCenterContractRoster432 d (l.map v):=by
  induction l with
  | nil=>rfl
  | cons i l ih=>
    simp only [actualTaggedRawContract432,actualRawCenterContractRoster432,List.map_cons,
      List.map_map,Function.comp_def,actualTaggedRawContractForget432]
    rw [←ih,List.map_map]
    simp [actualTaggedRawContractForget432,actualRawCenterTermScale432,
      actualRawCenterTermPrepend432]

theorem actualTaggedRawContractNodes432 (v:I→V)(d:Module.Dual ℂ V)(l:List I):
    ∀t∈actualTaggedRawContract432 v d l,
      (t.removed::t.survivors).Perm l:=by
  induction l with
  | nil=>simp [actualTaggedRawContract432]
  | cons i l ih=>
    intro t ht
    rw [actualTaggedRawContract432,List.mem_cons] at ht
    rcases ht with rfl|ht
    · exact List.Perm.refl _
    · obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ht
      exact (List.Perm.swap i u.removed u.survivors).trans
        ((ih u hu).cons i)

structure ActualTaggedRawCenteredTerm432 (I:Type*) where
  scalar:ℂ
  survivors:List I
  contacts:List (I×I)

def actualTaggedRawCenter432 (v:I→V)(B:LinearMap.BilinForm ℂ V):
    List I→List (ActualTaggedRawCenteredTerm432 I)
  | []=>[⟨1,[],[]⟩]
  | i::l=>
    let R:=actualTaggedRawCenter432 v B l
    R.map (fun t=>⟨t.scalar,i::t.survivors,t.contacts⟩)++
      R.flatMap fun t=>(actualTaggedRawContract432 v (B (v i)) t.survivors).map
        (fun p=>⟨(-t.scalar)*p.scalar,p.survivors,(i,p.removed)::t.contacts⟩)

def actualTaggedRawCenterForget432 (v:I→V)(t:ActualTaggedRawCenteredTerm432 I):
    ActualRawCenterWordTerm432 V:=(t.scalar,t.survivors.map v)

theorem actualTaggedRawCenterForgetExact432 (v:I→V)(B:LinearMap.BilinForm ℂ V)(l:List I):
    (actualTaggedRawCenter432 v B l).map (actualTaggedRawCenterForget432 v)=
      actualRawCenterChangeRoster432 B (l.map v):=by
  induction l with
  | nil=>rfl
  | cons i l ih=>
    simp only [actualTaggedRawCenter432,actualRawCenterChangeRoster432,List.map_cons,
      List.map_append,List.map_flatMap]
    rw [←ih,List.map_map,List.map_map]
    congr 1
    rw [List.flatMap_map]
    apply List.flatMap_congr
    intro t _
    simp only [List.map_map,Function.comp_def,actualTaggedRawCenterForget432]
    rw [←actualTaggedRawContractForgetExact432 v (B (v i)) t.survivors,List.map_map]
    rfl

def actualTaggedRawWholeCenter432 (v:I→V)(B:LinearMap.BilinForm ℂ V)(l:List I):
    List (ActualTaggedRawCenteredTerm432 I):=
  (actualTaggedRawCenter432 v B l).map fun t=>{t with survivors:=t.survivors.reverse}

theorem actualTaggedRawWholeCenterForgetExact432 (v:I→V)(B:LinearMap.BilinForm ℂ V)(l:List I):
    (actualTaggedRawWholeCenter432 v B l).map (actualTaggedRawCenterForget432 v)=
      actualRawWholeCenteredRoster432 B (l.map v):=by
  unfold actualTaggedRawWholeCenter432 actualRawWholeCenteredRoster432
  rw [←actualTaggedRawCenterForgetExact432 v B l,List.map_map,List.map_map]
  apply List.map_congr_left
  intro t _
  simp [actualTaggedRawCenterForget432,actualRawCenterTermReverse432,List.map_reverse]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualTaggedRawContractForgetExact432
#print axioms Step17Source.Occupied.HardTwo.actualTaggedRawContractNodes432
#print axioms Step17Source.Occupied.HardTwo.actualTaggedRawWholeCenterForgetExact432


namespace Step17Source.Occupied.HardTwo
open CliffordAlgebra
variable {I V:Type*}[AddCommGroup V][Module ℂ V]

def actualTaggedRawContactNodes432 (l:List (I×I)):List I:=
  l.flatMap fun p=>[p.1,p.2]

theorem actualTaggedRawCenterNodes432 (v:I→V)(B:LinearMap.BilinForm ℂ V)(l:List I):
    ∀t∈actualTaggedRawCenter432 v B l,
      (t.survivors++actualTaggedRawContactNodes432 t.contacts).Perm l:=by
  induction l with
  | nil=>
    intro t ht
    have he:t=⟨1,[],[]⟩:=by simpa [actualTaggedRawCenter432] using ht
    subst t
    exact List.Perm.refl _
  | cons i l ih=>
    intro t ht
    rw [actualTaggedRawCenter432,List.mem_append] at ht
    rcases ht with ht|ht
    · obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ht
      exact (ih u hu).cons i
    · obtain ⟨u,hu,hm⟩:=List.mem_flatMap.mp ht
      obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hm
      let q:=actualTaggedRawContactNodes432 u.contacts
      have hpnode:=actualTaggedRawContractNodes432 v (B (v i)) u.survivors p hp
      change (p.survivors++([i,p.removed]++q)).Perm (i::l)
      have hfirst:(p.survivors++([i,p.removed]++q)).Perm
          (([i,p.removed]++p.survivors)++q):=by
        rw [←List.append_assoc]
        exact List.perm_append_comm.append_right q
      exact hfirst.trans (((hpnode.append_right q).cons i).trans ((ih u hu).cons i))

theorem actualTaggedRawContractNonzero432 (v:I→V)(d:Module.Dual ℂ V)(l:List I):
    ∀t∈actualTaggedRawContract432 v d l,t.scalar≠0→d (v t.removed)≠0:=by
  induction l with
  | nil=>simp [actualTaggedRawContract432]
  | cons i l ih=>
    intro t ht hn
    rw [actualTaggedRawContract432,List.mem_cons] at ht
    rcases ht with rfl|ht
    · exact hn
    · obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ht
      exact ih u hu (fun h=>hn (by simp [h]))

theorem actualTaggedRawCenterContactsNonzero432 (v:I→V)(B:LinearMap.BilinForm ℂ V)(l:List I):
    ∀t∈actualTaggedRawCenter432 v B l,t.scalar≠0→
      ∀p∈t.contacts,B (v p.1) (v p.2)≠0:=by
  induction l with
  | nil=>
    intro t ht hn p hp
    have he:t=⟨1,[],[]⟩:=by simpa [actualTaggedRawCenter432] using ht
    subst t
    simp at hp
  | cons i l ih=>
    intro t ht hn p hp
    rw [actualTaggedRawCenter432,List.mem_append] at ht
    rcases ht with ht|ht
    · obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ht
      exact ih u hu hn p hp
    · obtain ⟨u,hu,hm⟩:=List.mem_flatMap.mp ht
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hm
      have hu0:u.scalar≠0:=fun h=>hn (by simp [h])
      have hw0:w.scalar≠0:=fun h=>hn (by simp [h])
      rcases List.mem_cons.mp hp with rfl|hp
      · exact actualTaggedRawContractNonzero432 v (B (v i)) u.survivors w hw hw0
      · exact ih u hu hu0 p hp

theorem actualTaggedRawWholeCenterContactsNonzero432 (v:I→V)(B:LinearMap.BilinForm ℂ V)(l:List I):
    ∀t∈actualTaggedRawWholeCenter432 v B l,t.scalar≠0→
      ∀p∈t.contacts,B (v p.1) (v p.2)≠0:=by
  intro t ht
  obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ht
  exact actualTaggedRawCenterContactsNonzero432 v B l u hu

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualTaggedRawCenterNodes432
#print axioms Step17Source.Occupied.HardTwo.actualTaggedRawWholeCenterContactsNonzero432


namespace Step17Source.Occupied.HardTwo
open CliffordAlgebra
variable {I V Y:Type*}[AddCommGroup V][Module ℂ V]

theorem actualTaggedRawWholeCenterNodes432 (v:I→V)(B:LinearMap.BilinForm ℂ V)(l:List I):
    ∀t∈actualTaggedRawWholeCenter432 v B l,
      (t.survivors++actualTaggedRawContactNodes432 t.contacts).Perm l:=by
  intro t ht
  obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ht
  exact ((List.reverse_perm u.survivors).append_right _).trans
    (actualTaggedRawCenterNodes432 v B l u hu)

theorem actualTaggedRawWholeCenterValue432 (v:I→V)(B:LinearMap.BilinForm ℂ V)
    (hB:B.toQuadraticMap=(0:QuadraticForm ℂ V)-0)(l:List I):
    actualRawCenterTermSum432
      ((actualTaggedRawWholeCenter432 v B l).map (actualTaggedRawCenterForget432 v))=
      reverse (Q:=(0:QuadraticForm ℂ V))
        (changeForm hB (actualExteriorVectorWord432 (l.map v))):=by
  rw [actualTaggedRawWholeCenterForgetExact432,actualRawWholeCenteredRosterValue432 B hB]

theorem actualTaggedRawWholeCenterContactLocal432 (v:I→V)(B:LinearMap.BilinForm ℂ V)
    (site:I→Y)(hlocal:∀i j,B (v i) (v j)≠0→site i=site j)(l:List I):
    ∀t∈actualTaggedRawWholeCenter432 v B l,t.scalar≠0→
      ∀p∈t.contacts,site p.1=site p.2:=by
  intro t ht hn p hp
  exact hlocal p.1 p.2 (actualTaggedRawWholeCenterContactsNonzero432 v B l t ht hn p hp)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualTaggedRawWholeCenterNodes432
#print axioms Step17Source.Occupied.HardTwo.actualTaggedRawWholeCenterValue432
#print axioms Step17Source.Occupied.HardTwo.actualTaggedRawWholeCenterContactLocal432

