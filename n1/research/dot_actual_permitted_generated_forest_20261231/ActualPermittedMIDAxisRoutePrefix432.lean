import ActualOrderedStationaryFrameTable432
import ActualPermittedMIDCellCoordinates432
import ActualFirstPhysicalCoverRectangle432

/-! Exact original coordinate-order MID tree path prefix law.
Route partial traversals remain monotone in their actual ordered
axes. No shortest modular path or numerical transport identity
is used to construct the tree. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators

def actualTreeAxesRoute432 (axes:List (Fin 4))(z:LiftVector):List Step:=
  axes.flatMap (fun i=>axisRoute i (z i))

theorem actualTreeAxisPrefixOther432 (i j:Fin 4)(h:i≠j)(z:ℤ)(k:ℕ):
    signedNet ((axisRoute i z).take k) j=0:=by
  by_cases hz:z<0 <;>
    simp [axisRoute,hz,List.take_replicate,signedNet,stepCount_replicate,h,h.symm]

theorem actualTreeAxisPrefixRestore432 (i:Fin 4)(z:ℤ)(k:ℕ):
    axisRoute i (signedNet ((axisRoute i z).take k) i)=(axisRoute i z).take k:=by
  by_cases hz:z<0
  · let r:=min k z.natAbs
    by_cases hr:r=0
    · simp [axisRoute,hz,List.take_replicate,signedNet,stepCount_replicate,r] at hr ⊢
      simp [hr]
    · have hn:(0:ℤ)<(r:ℤ):=by exact_mod_cast Nat.pos_of_ne_zero hr
      simp [axisRoute,hz,List.take_replicate,signedNet,stepCount_replicate,r,hn,
        show -(r:ℤ)<0 by omega]
  · simp [axisRoute,hz,List.take_replicate,signedNet,stepCount_replicate]

theorem actualTreeAxesPrefixOutside432
    (axes:List (Fin 4))(z:LiftVector)(j:Fin 4)(hj:j∉axes)(k:ℕ):
    signedNet ((actualTreeAxesRoute432 axes z).take k) j=0:=by
  induction axes generalizing k with
  | nil=>simp [actualTreeAxesRoute432,signedNet]
  | cons i axes ih=>
    have h0:j≠i:=fun h=>hj (by simp [h])
    have h1:j∉axes:=fun h=>hj (by simp [h])
    simp only [actualTreeAxesRoute432,List.flatMap_cons,List.take_append,signedNet_append]
    rw [actualTreeAxisPrefixOther432 i j h0.symm,ih h1]
    simp

theorem actualTreeAxesRouteCongr432 (axes:List (Fin 4))(z w:LiftVector)
    (h:∀i∈axes,z i=w i):
    actualTreeAxesRoute432 axes z=actualTreeAxesRoute432 axes w:=by
  induction axes with
  | nil=>rfl
  | cons i axes ih=>
    simp only [actualTreeAxesRoute432,List.flatMap_cons]
    rw [h i (by simp)]
    congr 1
    exact ih (fun j hj=>h j (by simp [hj]))

/-- Prefix reconstructs as the same coordinate-order route with
its exact lifted net, after replacing the original full offset
by the partial offset. This is the core tree prefix fact. -/
theorem actualTreeAxesPrefixRestore432
    (axes:List (Fin 4))(haxes:axes.Nodup)(z:LiftVector)(k:ℕ):
    actualTreeAxesRoute432 axes (fun j=>signedNet ((actualTreeAxesRoute432 axes z).take k) j)=
      (actualTreeAxesRoute432 axes z).take k:=by
  induction axes generalizing k with
  | nil=>rfl
  | cons i axes ih=>
    have hn: i∉axes:=(List.nodup_cons.mp haxes).1
    have hd:axes.Nodup:=(List.nodup_cons.mp haxes).2
    let a:=axisRoute i (z i)
    let p:=actualTreeAxesRoute432 axes z
    have ht:(actualTreeAxesRoute432 (i::axes) z).take k=
        a.take k ++ p.take (k-a.length):=by
      simp [actualTreeAxesRoute432,a,p,List.take_append]
    rw [ht]
    simp only [actualTreeAxesRoute432,List.flatMap_cons,signedNet_append]
    have hz:signedNet (p.take (k-a.length)) i=0:=
      actualTreeAxesPrefixOutside432 axes z i hn _
    rw [hz,add_zero,actualTreeAxisPrefixRestore432]
    congr 1
    have he:actualTreeAxesRoute432 axes
      (fun j=>signedNet (a.take k) j+signedNet (p.take (k-a.length)) j)=
        actualTreeAxesRoute432 axes
          (fun j=>signedNet (p.take (k-a.length)) j):=by
      apply actualTreeAxesRouteCongr432
      intro j hj
      have hij:i≠j:=fun h=>hn (h.symm ▸ hj)
      rw [actualTreeAxisPrefixOther432 i j hij,zero_add]
    rw [he,ih hd]

def actualTreeOrderAxes432 (σ:FrameOrder):List (Fin 4):=
  [σ 0,σ 1,σ 2,σ 3]

theorem actualTreeOrderAxesNodup432 (σ:FrameOrder):
    (actualTreeOrderAxes432 σ).Nodup:=by
  simp [actualTreeOrderAxes432,σ.injective.eq_iff]

theorem actualTreeOrderedRoute_eq432 (σ:FrameOrder)(z:LiftVector):
    actualTreeAxesRoute432 (actualTreeOrderAxes432 σ) z=actualOrderedLiftRoute σ z:=by
  simp [actualTreeAxesRoute432,actualTreeOrderAxes432,actualOrderedLiftRoute,
    List.append_assoc]

theorem actualTreeOrderedPrefixRestore432 (σ:FrameOrder)(z:LiftVector)(k:ℕ):
    actualOrderedLiftRoute σ (fun j=>signedNet ((actualOrderedLiftRoute σ z).take k) j)=
      (actualOrderedLiftRoute σ z).take k:=by
  simp_rw [←actualTreeOrderedRoute_eq432]
  exact actualTreeAxesPrefixRestore432 _ (actualTreeOrderAxesNodup432 σ) z k

theorem actualTreeAxisPrefixBound432 (i:Fin 4)(z:ℤ)(k:ℕ):
    min 0 z≤signedNet ((axisRoute i z).take k) i ∧
      signedNet ((axisRoute i z).take k) i≤max 0 z:=by
  by_cases hz:z<0
  · simp [axisRoute,hz,List.take_replicate,signedNet,stepCount_replicate]
    have hn:z.natAbs=Int.toNat (-z):=by omega
    omega
  · simp [axisRoute,hz,List.take_replicate,signedNet,stepCount_replicate]
    omega

theorem actualTreeAxesPrefixBound432
    (axes:List (Fin 4))(haxes:axes.Nodup)(z:LiftVector)(j:Fin 4)(k:ℕ):
    min 0 (z j)≤signedNet ((actualTreeAxesRoute432 axes z).take k) j ∧
      signedNet ((actualTreeAxesRoute432 axes z).take k) j≤max 0 (z j):=by
  induction axes generalizing k with
  | nil=>simp [actualTreeAxesRoute432,signedNet,min_le_left,le_max_left]
  | cons i axes ih=>
    have hn:i∉axes:=(List.nodup_cons.mp haxes).1
    have hd:axes.Nodup:=(List.nodup_cons.mp haxes).2
    simp only [actualTreeAxesRoute432,List.flatMap_cons,List.take_append,signedNet_append]
    by_cases h:i=j
    · subst j
      rw [actualTreeAxesPrefixOutside432 axes z i hn,add_zero]
      exact actualTreeAxisPrefixBound432 i (z i) k
    · rw [actualTreeAxisPrefixOther432 i j h,zero_add]
      exact ih hd _

theorem actualTreeOrderedPrefixBound432 (σ:FrameOrder)(z:LiftVector)(j:Fin 4)(k:ℕ):
    min 0 (z j)≤signedNet ((actualOrderedLiftRoute σ z).take k) j ∧
      signedNet ((actualOrderedLiftRoute σ z).take k) j≤max 0 (z j):=by
  rw [←actualTreeOrderedRoute_eq432]
  exact actualTreeAxesPrefixBound432 _ (actualTreeOrderAxesNodup432 σ) z j k

variable (N M:ℕ+) (L:ℕ)

/-- Actual chosen ordinary MID tree tag: one original coordinate
order per genuine final output block, not one tag per region or
one new sampled path per numerical derivative. -/
abbrev ActualPermittedMIDTreeTag432 := Paper.Lattice M→FrameOrder

def actualPermittedMIDTreeCellRoute432
    (tag:ActualPermittedMIDTreeTag432 M)(u:Paper.Lattice M)
    (r:ActualMIDCellOffset432 L):List Step:=
  actualOrderedLiftRoute (tag u)
    (fun j=>(r j).val-(((L-1)/2:ℕ):ℤ))

def actualPermittedMIDTreeRoot432 (cutN:Paper.Lattice N)(x:Paper.Lattice N):
    Paper.Lattice N:=
  actualFirstMIDRootGrid432 N M L cutN (actualMIDCellParent432 N M L cutN x)

def actualPermittedMIDTreeRoute432 (hL:0<L)(cutN:Paper.Lattice N)
    (tag:ActualPermittedMIDTreeTag432 M)(x:Paper.Lattice N):List Step:=
  actualPermittedMIDTreeCellRoute432 M L tag (actualMIDCellParent432 N M L cutN x)
    (actualMIDCellOffset432 N L hL cutN x)

/-- Exact true physical root endpoint of this chosen MID route. -/
theorem actualPermittedMIDTreeRouteEnd432 (hL:0<L)(hNM:N.val=L*M.val)
    (cutN:Paper.Lattice N)(tag:ActualPermittedMIDTreeTag432 M)(x:Paper.Lattice N):
    actualOccupiedPaperRouteEnd (actualPermittedMIDTreeRoot432 N M L cutN x)
      (actualPermittedMIDTreeRoute432 N M L hL cutN tag x)=x:=by
  rw [actualPhysicalRouteEndCover432]
  unfold actualPermittedMIDTreeRoot432 actualPermittedMIDTreeRoute432
    actualPermittedMIDTreeCellRoute432 actualPhysicalCoverPoint432
  simp_rw [actualOrderedLiftNet]
  rw [←actualMIDCellDecodeEncode432 N M L hL hNM cutN x]
  funext j
  simp [actualMIDCellEncode432] <;> push_cast <;> ring

/-- The actual coordinate-order prefix has a true centered
offset within the same physical final cell, not merely reduced
modular endpoint. Thus every prefix is the actual generated
root path of its endpoint. -/
theorem actualPermittedMIDTreePrefix432
    (hL:0<L)(hNM:N.val=L*M.val)(cutN:Paper.Lattice N)
    (tag:ActualPermittedMIDTreeTag432 M)(u:Paper.Lattice M)
    (r:ActualMIDCellOffset432 L)(k:ℕ):
    let p:=(actualPermittedMIDTreeCellRoute432 M L tag u r).take k
    let x:=actualOccupiedPaperRouteEnd (actualFirstMIDRootGrid432 N M L cutN u) p
    actualMIDCellParent432 N M L cutN x=u ∧
      actualPermittedMIDTreeRoute432 N M L hL cutN tag x=p:=by
  dsimp
  let z:LiftVector:=fun j=>(r j).val-(((L-1)/2:ℕ):ℤ)
  let p:=(actualOrderedLiftRoute (tag u) z).take k
  let c:ℕ:=(L-1)/2
  have hb(j:Fin 4):0≤signedNet p j+(c:ℤ) ∧ signedNet p j+(c:ℤ)<L:=by
    have h:=actualTreeOrderedPrefixBound432 (tag u) z j k
    have h0:0≤(r j).val:=Nat.zero_le _
    have h1:=(r j).isLt
    have hc:c<L:=by dsimp [c]; omega
    dsimp [z] at h
    dsimp [p,c]
    omega
  let r':ActualMIDCellOffset432 L:=fun j=>⟨(signedNet p j+(c:ℤ)).toNat,by
    have h:=hb j
    omega⟩
  have hr(j:Fin 4):((r' j).val:ℤ)-c=signedNet p j:=by
    have h:=hb j
    dsimp [r']
    rw [Int.toNat_of_nonneg h.1]
    ring
  have he:actualOccupiedPaperRouteEnd (actualFirstMIDRootGrid432 N M L cutN u) p=
      actualMIDCellEncode432 N M L cutN u r':=by
    rw [actualPhysicalRouteEndCover432]
    funext j
    simp [actualPhysicalCoverPoint432,actualMIDCellEncode432,←hr] <;> push_cast <;> ring
  change actualMIDCellParent432 N M L cutN
      (actualOccupiedPaperRouteEnd (actualFirstMIDRootGrid432 N M L cutN u) p)=u ∧ _
  rw [he,actualMIDCellParentEncode432 N M L hL hNM]
  refine ⟨rfl,?_⟩
  unfold actualPermittedMIDTreeRoute432 actualPermittedMIDTreeCellRoute432
  rw [he,actualMIDCellParentEncode432 N M L hL hNM,actualMIDCellOffsetEncode432 N M L hL hNM]
  simp_rw [hr]
  exact actualTreeOrderedPrefixRestore432 (tag u) z k

/-- The generated MID family fixes every actual prescribed root;
its path at that root is empty. -/
theorem actualPermittedMIDTreeOnRoot432
    (hL:0<L)(hNM:N.val=L*M.val)(cutN:Paper.Lattice N)
    (tag:ActualPermittedMIDTreeTag432 M)(u:Paper.Lattice M):
    actualPermittedMIDTreeRoot432 N M L cutN
      (actualFirstMIDRootGrid432 N M L cutN u)=actualFirstMIDRootGrid432 N M L cutN u ∧
    actualPermittedMIDTreeRoute432 N M L hL cutN tag
      (actualFirstMIDRootGrid432 N M L cutN u)=[]:=by
  rw [←actualMIDCellEncodeCenter432 N M L hL cutN u]
  unfold actualPermittedMIDTreeRoot432 actualPermittedMIDTreeRoute432
  rw [actualMIDCellParentEncode432 N M L hL hNM,
    actualMIDCellOffsetEncode432 N M L hL hNM]
  constructor
  · exact (actualMIDCellEncodeCenter432 N M L hL cutN u).symm
  · simp [actualPermittedMIDTreeCellRoute432,actualMIDCellCenter432,
      actualOrderedLiftRoute,axisRoute]

/-- Whole generated MID route prefix at a decoded arbitrary site. -/
theorem actualPermittedMIDTreeWholePrefix432
    (hL:0<L)(hNM:N.val=L*M.val)(cutN:Paper.Lattice N)
    (tag:ActualPermittedMIDTreeTag432 M)(x:Paper.Lattice N)(k:ℕ):
    let p:=(actualPermittedMIDTreeRoute432 N M L hL cutN tag x).take k
    let y:=actualOccupiedPaperRouteEnd (actualPermittedMIDTreeRoot432 N M L cutN x) p
    actualPermittedMIDTreeRoot432 N M L cutN y=
      actualPermittedMIDTreeRoot432 N M L cutN x ∧
    actualPermittedMIDTreeRoute432 N M L hL cutN tag y=p:=by
  have h:=actualPermittedMIDTreePrefix432 N M L hL hNM cutN tag
    (actualMIDCellParent432 N M L cutN x) (actualMIDCellOffset432 N L hL cutN x) k
  dsimp [actualPermittedMIDTreeRoute432,actualPermittedMIDTreeRoot432] at *
  exact ⟨congrArg (actualFirstMIDRootGrid432 N M L cutN) h.1,h.2⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualTreeOrderedPrefixRestore432
