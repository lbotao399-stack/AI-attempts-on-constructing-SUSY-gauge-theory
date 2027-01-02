import ActualOldNativeOriginalMeshLift432

namespace XuGap.ActualRepairRectCuts432
open ActualNativeFaceSelectorBall851 ActualFiniteSU2OverlapU01
 ActualRepairReferenceCell851
noncomputable section
variable {n:ℕ}[NeZero n]{Cell:Type}

def actualRepairAxisUnit432 (i:Fin 4):Index:=fun j=>if i=j then 1 else 0

theorem actualRepairUnitLength432(x:Index)(i:Fin 4):
    actualIntegerL1Nat432 x (x+actualRepairAxisUnit432 i)=1:=by
  unfold actualIntegerL1Nat432
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hh:∑j∈Finset.univ.erase i,(x j-(x+actualRepairAxisUnit432 i) j).natAbs=0:=by
    apply Finset.sum_eq_zero
    intro j hj
    have he:j≠i:=(Finset.mem_erase.mp hj).1
    simp [actualRepairAxisUnit432,Pi.add_apply,Ne.symm he]
  rw [hh,zero_add]
  simp [actualRepairAxisUnit432,Pi.add_apply]

theorem actualRepairUnitOrientation432(x y:Index)(h:actualIntegerL1Nat432 x y=1):
    ∃i:Fin 4,y=x+actualRepairAxisUnit432 i∨x=y+actualRepairAxisUnit432 i:=by
  classical
  have hi:∃i:Fin 4,0<(x i-y i).natAbs:=by
    by_contra! hn
    have h0:actualIntegerL1Nat432 x y=0:=by
      unfold actualIntegerL1Nat432
      exact Finset.sum_eq_zero (fun j _=>Nat.eq_zero_of_le_zero (hn j))
    omega
  obtain ⟨i,hi⟩:=hi
  have hEq:=h
  unfold actualIntegerL1Nat432 at hEq
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hEq
  have hI:(x i-y i).natAbs=1:=by omega
  have hRest:∑j∈Finset.univ.erase i,(x j-y j).natAbs=0:=by omega
  have hOther:∀ j:Fin 4,j≠i  →  x j=y j:=by
    intro j hj
    have hh:(x j-y j).natAbs≤∑k∈Finset.univ.erase i,(x k-y k).natAbs:=
      Finset.single_le_sum (f:=fun k:Fin 4=>(x k-y k).natAbs) (fun k _=>Nat.zero_le _) (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
    rw [hRest] at hh
    omega
  have hor:y i=x i+1∨x i=y i+1:=by omega
  refine ⟨i,?_⟩
  rcases hor with hp|hm
  · left;funext j
    by_cases he:j=i
    · subst j;simpa [actualRepairAxisUnit432,Pi.add_apply] using hp
    · simpa [actualRepairAxisUnit432,Pi.add_apply,Ne.symm he] using (hOther j he).symm
  · right;funext j
    by_cases he:j=i
    · subst j;simpa [actualRepairAxisUnit432,Pi.add_apply] using hm
    · simpa [actualRepairAxisUnit432,Pi.add_apply,Ne.symm he] using hOther j he

theorem actualRepairIntegerInteriorOrBoundary432(P:Rect)(x:Index)(hx:integralContains432 P x):
    relInterior P (fun j=>(x j:ℚ))∨actualBoundaryVertex432 P x:=by
  classical
  by_cases h:relInterior P (fun j=>(x j:ℚ))
  · exact Or.inl h
  · right
    unfold relInterior at h
    push_neg at h
    obtain ⟨j,hj⟩:=h
    have hne:P.lo j≠P.hi j:=by
      intro he
      have hh:=hx j
      have hv:x j=P.lo j:=by omega
      simp [he,hv] at hj
    have hActive:j∈active P:=by
      have ho:=P.ordered j
      simp [active];omega
    rw [if_neg hne] at hj
    have hh:=hx j
    by_cases hl:x j=P.lo j
    · exact ⟨j,false,hActive,hx,by simpa using hl⟩
    · have hR:x j=P.hi j:=by
        by_contra hr
        have h1:P.lo j<x j:=by omega
        have h2:x j<P.hi j:=by omega
        exact hj ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
      exact ⟨j,true,hActive,hx,by simpa using hR⟩

/-- From genuine lifted midpoint/vertex geometry to the complete
one-cell mesh receipt used by actual ratio adjustment. The vertex set is
the real projected integer cell, and every stored edge is in its
unique unit lift. Only positive same-facet edge membership is needed. -/
def actualRepairOneMeshFromLifted432
    (C:CellComplex (n:=n) (Cell:=Cell))(owner:ActualFiniteSU2OverlapU01.Site n  →  Cell)
    (vert:Cell  →  Set (ActualFiniteSU2OverlapU01.Site n))(c:Cell)(P:Rect)
    (hw:∀ j,P.hi j-P.lo j<(n:ℤ))
    (hv:∀ x,x∈vert c↔∃z,integralContains432 P z∧actualRepairMeshPhysical432 z=x)
    (hInterior:∀ z,relInterior P (fun j=>(z j:ℚ)) → owner (actualRepairMeshPhysical432 z)=c)
    (hClosure:∀ e∈C.closure c,∃z:Index,integralContains432 P z ∧
      integralContains432 P (z+actualRepairAxisUnit432 e.2)∧
      actualRepairMeshPhysical432 z=e.1 ∧
      actualRepairMeshPhysical432 (z+actualRepairAxisUnit432 e.2)=ActualFiniteSU2OverlapU01.advance e.1 e.2)
    (hFacet:∀ j b z i,actualBoundaryFaceVertex432 P j b z → 
      actualBoundaryFaceVertex432 P j b (z+actualRepairAxisUnit432 i) → 
      let e:ActualFiniteSU2OverlapU01.Link n:=(actualRepairMeshPhysical432 z,i)
      e∈C.closure c∧C.owns e≠c∧ActualFiniteSU2OverlapU01.advance e.1 i=actualRepairMeshPhysical432 (z+actualRepairAxisUnit432 i)):
    ActualRepairOneMesh432 C owner vert c P:=by
  classical
  refine {
    lift:=actualRepairMeshLift432 P
    boundary:=actualRepairIntegerBoundary432 P
    boundaryMem:=actualRepairIntegerBoundaryMem432 P
    liftPhysical:=actualRepairMeshLiftPhysical432 P hw
    physicalLift:=fun x hx=>(actualRepairMeshLiftSpec432 P x ((hv x).mp hx)).2
    vertexIntegral:=fun x hx=>(actualRepairMeshLiftSpec432 P x ((hv x).mp hx)).1
    boundaryOwner:=?_
    endVertex:=?_
    edgeLength:=?_
    sameFacetEdge:=?_ }
  · intro x hx ho
    have hl:=actualRepairMeshLiftSpec432 P x ((hv x).mp hx)
    rcases actualRepairIntegerInteriorOrBoundary432 P _ hl.1 with hi|hb
    · exfalso
      have hh:=hInterior _ hi
      rw [hl.2] at hh
      exact ho hh
    · exact hb
  · intro e he
    obtain ⟨z,hz,hz',h1,h2⟩:=hClosure e he
    exact ⟨(hv _).mpr ⟨z,hz,h1⟩,(hv _).mpr ⟨z+actualRepairAxisUnit432 e.2,hz',h2⟩⟩
  · intro e he
    obtain ⟨z,hz,hz',h1,h2⟩:=hClosure e he
    rw [←h2,←h1,actualRepairMeshLiftPhysical432 P hw z hz,
      actualRepairMeshLiftPhysical432 P hw _ hz']
    exact actualRepairUnitLength432 z e.2
  · intro j b x y hx hy hxy
    obtain ⟨i,hi|hi⟩:=actualRepairUnitOrientation432 x y hxy
    · subst y
      obtain ⟨he,ho,hadv⟩:=hFacet j b x i hx hy
      exact ⟨(actualRepairMeshPhysical432 x,i),he,ho,Or.inl ⟨rfl,hadv⟩⟩
    · subst x
      obtain ⟨he,ho,hadv⟩:=hFacet j b y i hy hx
      exact ⟨(actualRepairMeshPhysical432 y,i),he,ho,Or.inr ⟨rfl,hadv⟩⟩
#print axioms actualRepairOneMeshFromLifted432
end
end XuGap.ActualRepairRectCuts432
