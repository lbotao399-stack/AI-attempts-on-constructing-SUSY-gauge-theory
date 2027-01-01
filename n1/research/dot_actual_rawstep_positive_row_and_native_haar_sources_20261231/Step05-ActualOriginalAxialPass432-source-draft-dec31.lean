import Step05ActualOriginalAxialSwap432
import Step05ActualOriginalCellInverseLift432

/-! Actual original axial fit on retained rectangular cell. Exact
coordinate ordered positive path, appended edge moves through
later-axis suffix ≤12H, then literal original passingCellRaw.
No alternate raw gauge law. -/
namespace XuGap.ActualRepairRectCuts432
open ActualNativeFaceSelectorBall851 ActualRepairInstructionOrbit851
  ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
  ActualRepairReferenceCell851 ActualRepairPathCompatibility851 ActualGeneratedSeedGeometry851
noncomputable section
variable {n:ℕ}[NeZero n]

def actualAxialAxis432(P:Rect)(x:Index)(j:Fin 4):List (Fin 4):=
  List.replicate (actualBoundaryOffset432 P x j) j

def actualAxialOrdered432(P:Rect)(x:Index):List (Fin 4):=
  actualAxialAxis432 P x 0++actualAxialAxis432 P x 1++
  actualAxialAxis432 P x 2++actualAxialAxis432 P x 3

def actualAxialPrefix432(P:Rect)(x:Index)(i:Fin 4):List (Fin 4):=
  if i=0 then actualAxialAxis432 P x 0 else
  if i=1 then actualAxialAxis432 P x 0++actualAxialAxis432 P x 1 else
  if i=2 then actualAxialAxis432 P x 0++actualAxialAxis432 P x 1++
    actualAxialAxis432 P x 2 else actualAxialOrdered432 P x

def actualAxialSuffix432(P:Rect)(x:Index)(i:Fin 4):List (Fin 4):=
  if i=0 then actualAxialAxis432 P x 1++actualAxialAxis432 P x 2++
      actualAxialAxis432 P x 3 else
  if i=1 then actualAxialAxis432 P x 2++actualAxialAxis432 P x 3 else
  if i=2 then actualAxialAxis432 P x 3 else []

theorem actualAxialSplit432(P:Rect)(x:Index)(i:Fin 4):
    actualAxialOrdered432 P x=actualAxialPrefix432 P x i++actualAxialSuffix432 P x i:=by
  fin_cases i <;> simp [actualAxialOrdered432,actualAxialPrefix432,actualAxialSuffix432,List.append_assoc]

theorem actualAxialOrderedCount432(P:Rect)(x:Index)(j:Fin 4):
    (actualAxialOrdered432 P x).count j=actualBoundaryOffset432 P x j:=by
  fin_cases j <;> simp [actualAxialOrdered432,actualAxialAxis432,List.count_append,List.count_replicate]

theorem actualAxialOrderedEnd432(P:Rect)(x:Index)(hx:integralContains432 P x):
    actualAxialPathEnd432 P.lo (actualAxialOrdered432 P x)=x:=by
  funext j
  rw [actualAxialEndCounts432,actualAxialOrderedCount432]
  unfold actualBoundaryOffset432
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hx j).1)]
  ring

theorem actualAxialSuffixNoOwn432(P:Rect)(x:Index)(i j:Fin 4)
    (h:j∈actualAxialSuffix432 P x i):j≠i:=by
  fin_cases i <;> simp [actualAxialSuffix432,actualAxialAxis432,List.mem_append] at h ⊢ <;> aesop

theorem actualAxialSuffixLength432(P:Rect)(x:Index)(H:ℕ)
    (hx:integralContains432 P x)(hw:∀j,P.hi j-P.lo j≤(4*H:ℤ))(i:Fin 4):
    (actualAxialSuffix432 P x i).length≤12*H:=by
  have hW:∀j,actualBoundaryOffset432 P x j≤4*H:=by
    intro j
    have hh:=actualBoundaryOffsetLeWidth432 P x j hx
    have hWidth:actualBoundaryWidth432 P j≤4*H:=by
      unfold actualBoundaryWidth432
      have hZ:((P.hi j-P.lo j).toNat:ℤ)=P.hi j-P.lo j:=
        Int.toNat_of_nonneg (sub_nonneg.mpr (P.ordered j))
      omega
    exact hh.trans hWidth
  have h1:=hW 1
  have h2:=hW 2
  have h3:=hW 3
  fin_cases i <;> simp [actualAxialSuffix432,actualAxialAxis432] <;> omega

theorem actualAxialOffsetStep432(P:Rect)(x:Index)(hx:integralContains432 P x)
    (i j:Fin 4):
    actualBoundaryOffset432 P (x+actualAxisUnit432 i) j=
      actualBoundaryOffset432 P x j+(if j=i then 1 else 0):=by
  unfold actualBoundaryOffset432 actualAxisUnit432
  have hh:=hx j
  by_cases he:j=i <;> simp [Pi.add_apply,he] <;> omega

theorem actualAxialOrderedSuccessor432(P:Rect)(x:Index)(hx:integralContains432 P x)(i:Fin 4):
    actualAxialOrdered432 P (x+actualAxisUnit432 i)=
      actualAxialPrefix432 P x i++i::actualAxialSuffix432 P x i:=by
  have hRep:∀m:ℕ,∀j:Fin 4,List.replicate (m+1) j=List.replicate m j++[j]:=by
    intro m j
    simp [List.replicate_add]
  fin_cases i <;>
    simp [actualAxialOrdered432,actualAxialPrefix432,actualAxialSuffix432,actualAxialAxis432,
      actualAxialOffsetStep432 P x hx,hRep,List.append_assoc]

theorem actualAxialAfterPrefixIn432(P:Rect)(x:Index)(prefix s:List (Fin 4))
    (h:actualAxialPathIn432 P x (prefix++s)):
    actualAxialPathIn432 P (actualAxialPathEnd432 x prefix) s:=by
  induction prefix generalizing x with
  | nil=>simpa [actualAxialPathEnd432] using h
  | cons i p ih=>
    exact ih _ (actualAxialTailIn432 P x i _ h)

theorem actualAxialWholePathIn432(P:Rect)(x:Index)(i:Fin 4)
    (hx:integralContains432 P x)(hy:integralContains432 P (x+actualAxisUnit432 i)):
    actualAxialPathIn432 P P.lo (actualAxialOrdered432 P x++[i]):=by
  intro j
  rw [List.count_append,actualAxialOrderedCount432]
  have hh:=hx j
  have hh':=hy j
  have hCast:((actualBoundaryOffset432 P x j:ℕ):ℤ)=x j-P.lo j:=
    Int.toNat_of_nonneg (sub_nonneg.mpr hh.1)
  by_cases he:j=i
  · subst j
    simp [hCast,actualAxisUnit432,Pi.add_apply] at hh' ⊢
    omega
  · simp [he,Ne.symm he,hCast,actualAxisUnit432,Pi.add_apply] at hh' ⊢
    omega

/-- Exact one-edge axial fit in actual lifted integer rectangle. -/
theorem actualAxialFitOneEdge432(P:Rect)(V:ActualFiniteSU2OverlapU01.Config n)
    (H:ℕ)(hw:∀j,P.hi j-P.lo j≤(4*H:ℤ))
    (τ:ℝ)(hτ:0≤τ)
    (hSmall:∀x j i,j≠i→integralContains432 P x→
      integralContains432 P (x+actualAxisUnit432 j)→
      integralContains432 P (x+actualAxisUnit432 i)→
      integralContains432 P (x+actualAxisUnit432 j+actualAxisUnit432 i)→
      chord (plaquetteGroup V (actualPhysicalMeshSite432 x) j i)≤τ)
    (x:Index)(i:Fin 4)(hx:integralContains432 P x)
    (hy:integralContains432 P (x+actualAxisUnit432 i)):
    chord (actualAxialPathProduct432 V P.lo (actualAxialOrdered432 P x)*
      V (actualPhysicalMeshSite432 x,i)*
      (actualAxialPathProduct432 V P.lo (actualAxialOrdered432 P (x+actualAxisUnit432 i)))⁻¹)
      ≤12*(H:ℝ)*τ:=by
  let prefix:=actualAxialPrefix432 P x i
  let suffix:=actualAxialSuffix432 P x i
  have hS:∀j∈suffix,j≠i:=fun j hj=>actualAxialSuffixNoOwn432 P x i j hj
  have hFull:=actualAxialWholePathIn432 P x i hx hy
  have hSplit:actualAxialOrdered432 P x=prefix++suffix:=actualAxialSplit432 P x i
  have hSucc:actualAxialOrdered432 P (x+actualAxisUnit432 i)=prefix++i::suffix:=
    actualAxialOrderedSuccessor432 P x hx i
  have hIn:actualAxialPathIn432 P (actualAxialPathEnd432 P.lo prefix) (suffix++[i]):=by
    apply actualAxialAfterPrefixIn432 P P.lo prefix
    rwa [List.append_assoc,←hSplit]
  have hMove:=actualAxialMoveAppend432 P V τ hτ hSmall i
    (actualAxialPathEnd432 P.lo prefix) suffix hS hIn
  have hPref:=actualAxialPrefixChord432 V P.lo prefix (suffix++[i]) (i::suffix)
  have hLeng:((suffix.length:ℕ):ℝ)≤12*(H:ℝ):=by
    exact_mod_cast actualAxialSuffixLength432 P x H hx hw i
  have hAppend:actualAxialPathProduct432 V P.lo (actualAxialOrdered432 P x++[i])=
      actualAxialPathProduct432 V P.lo (actualAxialOrdered432 P x)*
        V (actualPhysicalMeshSite432 x,i):=by
    rw [actualAxialAppend432,actualAxialOrderedEnd432 P x hx]
    simp [actualAxialPathProduct432]
  rw [←hAppend,hSucc,hSplit,List.append_assoc,hPref]
  exact hMove.trans (mul_le_mul_of_nonneg_right hLeng hτ)

variable {H:ℕ}(r:ℕ)
variable (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
variable (originalCubes:Finset (PeriodicRect432 n H))
local notation "Cell" => ActualPeriodicCell432 r a originalCubes

/-- Literal actual Compact native raw pass from all unit plaquettes
of the same original cell's true lift. The fit field on actual
tuple sites uses the unique inverse lift; no independent frame
or alternative source. -/
theorem actualOriginalAxialCellPass432
    (G:ActualPeriodicStratificationReceipt432 r a originalCubes)
    (hlarge:8*H<n)(V:ActualFiniteSU2OverlapU01.Config n)(c:Cell)
    (τ a0:ℝ)(hτ:0≤τ)(hSmallPrice:12*(H:ℝ)*τ≤a0)
    (hSmall:∀x j i,j≠i→
      integralContains432 (standardRectLift432 c.val) x→
      integralContains432 (standardRectLift432 c.val) (x+actualAxisUnit432 j)→
      integralContains432 (standardRectLift432 c.val) (x+actualAxisUnit432 i)→
      integralContains432 (standardRectLift432 c.val) (x+actualAxisUnit432 j+actualAxisUnit432 i)→
      chord (plaquetteGroup V (actualPhysicalMeshSite432 x) j i)≤τ):
    passes (actualPeriodicCellComplex432 r a originalCubes G) V c a0:=by
  let P:=standardRectLift432 c.val
  let g:=actualPhysicalRatioExtension432 c.val
    (fun x=>actualAxialPathProduct432 V P.lo (actualAxialOrdered432 P x))
  refine ⟨g,?_⟩
  intro e he
  have hMid:periodicRectContains432 c.val (actualStoredLinkMid432 e):=(Finset.mem_filter.mp he).2
  obtain ⟨x,hx,hy,hX,hY⟩:=actualPhysicalStoredEdgeLift432 c.val e hMid
  have hgX:g e.1=actualAxialPathProduct432 V P.lo (actualAxialOrdered432 P x):=by
    rw [←hX];exact actualPhysicalRatioExtensionOnMesh432 c.val hlarge _ x hx
  have hgY:g (ActualFiniteSU2OverlapU01.advance e.1 e.2)=
      actualAxialPathProduct432 V P.lo (actualAxialOrdered432 P (x+actualAxisUnit432 e.2)):=by
    rw [←hY];exact actualPhysicalRatioExtensionOnMesh432 c.val hlarge _ _ hy
  rw [hgX,hgY,←hX]
  exact (actualAxialFitOneEdge432 P V H (standardWidthBound432 c.val) τ hτ hSmall x e.2 hx hy).trans hSmallPrice

theorem actualOriginalAxialPassRaw432
    (G:ActualPeriodicStratificationReceipt432 r a originalCubes)
    (hlarge:8*H<n)(V:ActualFiniteSU2OverlapU01.Config n)(c:Cell)
    (τ a0:ℝ)(hτ:0≤τ)(hPrice:12*(H:ℝ)*τ≤a0)
    (hSmall:∀x j i,j≠i→
      integralContains432 (standardRectLift432 c.val) x→
      integralContains432 (standardRectLift432 c.val) (x+actualAxisUnit432 j)→
      integralContains432 (standardRectLift432 c.val) (x+actualAxisUnit432 i)→
      integralContains432 (standardRectLift432 c.val) (x+actualAxisUnit432 j+actualAxisUnit432 i)→
      chord (plaquetteGroup V (actualPhysicalMeshSite432 x) j i)≤τ)
    (g:Cell→ActualFiniteSU2OverlapU01.Site n→SU2)
    (e:ActualFiniteSU2OverlapU01.Link n)
    (he:e∈(actualPeriodicCellComplex432 r a originalCubes G).closure c):
    repairedReference (actualPeriodicCellComplex432 r a originalCubes G) V a0 g e=V e:=
  passingCellRaw (actualPeriodicCellComplex432 r a originalCubes G) V a0 g c
    (actualOriginalAxialCellPass432 r a originalCubes G hlarge V c τ a0 hτ hPrice hSmall) e he

/-- The literal actual repair guard can be the original true
plaquette-origin window about a tested edge. Every cell square
origin is within 4H (native torus sup distance) of the anchor.
The actual original full guard roster is larger; this is its
specific small-plaquette sufficient subwindow. -/
theorem actualOriginalAxialRawLocal432
    (G:ActualPeriodicStratificationReceipt432 r a originalCubes)
    (hlarge:8*H<n)(V:ActualFiniteSU2OverlapU01.Config n)(e:ActualFiniteSU2OverlapU01.Link n)
    (τ a0:ℝ)(hτ:0≤τ)(hPrice:12*(H:ℝ)*τ≤a0)
    (hSmall:∀x:ActualFiniteSU2OverlapU01.Site n,∀j i,j≠i→
      nativeSupDist (toNativeSite e.1) (toNativeSite x)≤4*H→
      chord (plaquetteGroup V x j i)≤τ)
    (g:Cell→ActualFiniteSU2OverlapU01.Site n→SU2):
    repairedReference (actualPeriodicCellComplex432 r a originalCubes G) V a0 g e=V e:=by
  let C:=actualPeriodicCellComplex432 r a originalCubes G
  let c:=C.owns e
  have he:e∈C.closure c:=C.ownedMem e
  have hMid:periodicRectContains432 c.val (actualStoredLinkMid432 e):=
    (Finset.mem_filter.mp he).2
  have hE:toNativeSite e.1∈actualPeriodicCellSites432 c.val:=
    (actualOriginalClosureEndpointsInCell432 c.val e hMid).1
  have hCell:∀x j i,j≠i→integralContains432 (standardRectLift432 c.val) x→
      integralContains432 (standardRectLift432 c.val) (x+actualAxisUnit432 j)→
      integralContains432 (standardRectLift432 c.val) (x+actualAxisUnit432 i)→
      integralContains432 (standardRectLift432 c.val) (x+actualAxisUnit432 j+actualAxisUnit432 i)→
      chord (plaquetteGroup V (actualPhysicalMeshSite432 x) j i)≤τ:=by
    intro x j i hne hx _ _ _
    have hInt:contains (standardRectLift432 c.val) (fun j=>(x j:ℚ)):=by
      intro k
      exact ⟨by exact_mod_cast (hx k).1,by exact_mod_cast (hx k).2⟩
    have hPer:periodicRectContains432 c.val (fun j=>(x j:ℚ)):=
      ⟨0,by simpa [shiftRect432,periodShiftVector432] using hInt⟩
    have hX:=actualIntegerPointInCellSites432 c.val x hPer
    have hN:toNativeSite (actualPhysicalMeshSite432 (n:=n) x)∈actualPeriodicCellSites432 c.val:=by
      rw [actualPhysicalMeshSiteNative432];exact hX
    exact hSmall _ j i hne (actualCellSiteDistance432 c.val _ _ hE hN)
  exact actualOriginalAxialPassRaw432 r a originalCubes G hlarge V c τ a0 hτ hPrice hCell g e he


#print axioms actualOriginalAxialCellPass432
#print axioms actualOriginalAxialRawLocal432
#print axioms actualOriginalAxialPassRaw432
end
end XuGap.ActualRepairRectCuts432
