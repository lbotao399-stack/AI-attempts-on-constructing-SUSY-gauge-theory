import Step05ActualOriginalCellInverseLift432
import Step05ActualOriginalLowerFrameInduction432

/-! Actual one-cell finite ratio extension adapter. This is the
last analytic component of original hGeom: actual full prior fit,
same V, original true boundary fit, actual finite mesh and
unique physical lift, no change of raw measure. Source-only. -/
namespace XuGap.ActualRepairRectCuts432
open ActualNativeFaceSelectorBall851 ActualRepairInstructionOrbit851
  ActualRepairReferenceCell851 ActualRepairReferenceSchedule851
  ActualFiniteSU2OverlapU01 ActualRepairCompactAngle851
  ActualRepairPathCompatibility851 ActualGeneratedSeedGeometry851
noncomputable section
variable {n:ℕ}[NeZero n]
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance : NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩

variable {H:ℕ}(r:ℕ)
variable (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
variable (originalCubes:Finset (PeriodicRect432 n H))
local notation "Cell" => ActualPeriodicCell432 r a originalCubes
local notation "Rank" => actualPeriodicDimensionRank432 r a originalCubes
local notation "Own" => actualVertexOwner432 r a originalCubes
local notation "Cpx" => actualPeriodicCellComplex432 r a originalCubes
local notation "Frame" => Cell→ActualFiniteSU2OverlapU01.Site n→SU2

/-- Actual finite correction for a positive-dimensional earlier
cell, dimension at most three. Constants A0,κ,C,M fixed independently
of C0 under the stipulated original width and previous fit sequence.
The quantitative price is the conservative native 360 ε^-4 A0/C0,
not the smaller mathematical bound. -/
theorem actualPositiveCellFill432
    (G:ActualPeriodicStratificationReceipt432 r a originalCubes)
    (V:ActualFiniteSU2OverlapU01.Config n)(d:Cell)
    (hlarge:8*H<n)(hd0:0<Rank d)(hd3:Rank d≤3)
    (C0 C M:ℕ)(h0:0<C0)(hC:0<C)(hM:6*(C+1)^2<M)
    (κ Kbefore Rfit Kafter:ℝ)(hκ:0≤κ)(hK:0≤Kbefore)(hR:0≤Rfit)
    (hWidthLow:∀j∈active (standardRectLift432 d.val),
      (C0:ℤ)≤(standardRectLift432 d.val).hi j-(standardRectLift432 d.val).lo j)
    (hWidthHigh:∀j∈active (standardRectLift432 d.val),
      (actualBoundaryWidth432 (standardRectLift432 d.val) j:ℝ)≤4*κ*C0)
    (hBig:1024*(max ((C0:ℝ)*(Rfit+Kbefore)) 2)*κ≤C)
    (hPrice:Rfit+360*((1/(16*(M:ℝ)))^4)⁻¹*
      (max ((C0:ℝ)*(Rfit+Kbefore)) 2)/(C0:ℝ)≤Kafter):
    ActualFilledCellSupplier432 r a originalCubes G V d Kbefore Rfit Kafter:=by
  classical
  intro old hOld f hf
  let P:=standardRectLift432 d.val
  let B:=actualRectBoundaryMesh432 P
  have hB:B.Nonempty:=actualRectBoundaryMeshNonempty432 P hd0
  let Hframe:=actualOwnerAssembledFrame432 r a originalCubes G old
  have hBfit:boundaryFit (Cpx G) V d Hframe Kbefore:=
    actualAssembledPhysicalBoundaryFit432 r a originalCubes G V d Kbefore old hOld.1 hOld.2
  let ratio:Index→SU2:=fun x=>actualRepairFrameRatio432 f Hframe (actualPhysicalMeshSite432 x)
  let A0:=max ((C0:ℝ)*(Rfit+Kbefore)) 2
  let A:=A0/(C0:ℝ)
  have hC0r:(0:ℝ)<C0:=by exact_mod_cast h0
  have hM0:0<M:=by omega
  have hM0r:(0:ℝ)<M:=by exact_mod_cast hM0
  have hA0:0≤A0:=le_trans (by norm_num : (0:ℝ)≤2) (le_max_right _ _)
  have hA:0≤A:=div_nonneg hA0 hC0r.le
  have hEdgePos:∀j b x i,
      actualBoundaryFaceVertex432 P j b x→
      actualBoundaryFaceVertex432 P j b (x+actualAxisUnit432 i)→
      chord (ratio x*(ratio (x+actualAxisUnit432 i))⁻¹)≤Rfit+Kbefore:=by
    intro j b x i hx hy
    let e:ActualFiniteSU2OverlapU01.Link n:=(actualPhysicalMeshSite432 x,i)
    obtain ⟨he,hne⟩:=actualPhysicalSameFacetBoundaryEdge432 r a originalCubes G hlarge d x i j b hx hy
    have hh:=actualRepairRatioEdge432 V f Hframe e Rfit Kbefore (hf e he) (hBfit e he hne)
    simpa [ratio,e,actualPhysicalMeshAdvance432] using hh
  have hEdge:∀j b x y,actualBoundaryFaceVertex432 P j b x→
      actualBoundaryFaceVertex432 P j b y→actualIntegerL1Nat432 x y=1→
      chord (ratio x*(ratio y)⁻¹)≤((C0:ℝ)*(Rfit+Kbefore))/(C0:ℝ):=by
    intro j b x y hx hy h
    have hCancel:((C0:ℝ)*(Rfit+Kbefore))/(C0:ℝ)=Rfit+Kbefore:=by field_simp
    rw [hCancel]
    obtain ⟨i,hi|hi⟩:=actualUnitL1Orientation432 x y h
    · subst y;exact hEdgePos j b x i hx hy
    · subst x
      have hh:=hEdgePos j b y i hy hx
      have he:(ratio (y+actualAxisUnit432 i)*(ratio y)⁻¹)=
        (ratio y*(ratio (y+actualAxisUnit432 i))⁻¹)⁻¹:=by group
      rw [he,chordInv];exact hh
  have hLip:∀x∈B,∀y∈B,chord (ratio x*(ratio y)⁻¹)≤A*actualBoundaryL1432 x y:=by
    intro x hx y hy
    exact actualBoundaryRatioLipschitz432 P ratio C0 h0 hWidthLow _
      (by positivity) hEdge x y
      ((actualRectBoundaryMeshMem432 P x).1 hx)
      ((actualRectBoundaryMeshMem432 P y).1 hy)
  let J:=C*M
  have hJ:0<J:=Nat.mul_pos hC hM0
  obtain ⟨hSmall,hCount⟩:=actualBoundaryFixedBinMargins432 C M A0 κ C0
      hC hM hA0 hκ hC0r hBig
  obtain ⟨p,hp⟩:=actualBoundaryRectangleHole432 P B
    (fun x hx=>(actualRectBoundaryMeshMem432 P x).1 hx)
    ratio A (4*κ*C0) hA (by positivity) hWidthHigh hLip M J hM0 hJ hd3 hSmall hCount
  let ε:ℝ:=1/(16*(M:ℝ))
  have hε:0<ε:=by dsimp [ε];positivity
  have hε1:ε≤1:=by
    dsimp [ε]
    apply (div_le_one (by positivity)).2
    have hh:(1:ℝ)≤M:=by exact_mod_cast hM0
    linarith
  have hHole:∀x∈B,ε≤chord (ratio x*p⁻¹):=by
    intro x hx
    have he:ratio x*p⁻¹=(p*(ratio x)⁻¹)⁻¹:=by group
    rw [he,chordInv];exact hp x hx
  obtain ⟨R,hReq,hRLip⟩:=actualBoundaryFiniteMeshFill432 B hB ratio p ε A hε hε1 hA hHole hLip
  let Rphys:=actualPhysicalRatioExtension432 d.val R
  let F:ActualFiniteSU2OverlapU01.Site n→SU2:=fun x=>Rphys x*f x
  refine ⟨F,?_,?_⟩
  · intro e he
    have hMid:periodicRectContains432 d.val (actualStoredLinkMid432 e):=(Finset.mem_filter.mp he).2
    obtain ⟨y,hy,hy',hY,hY'⟩:=actualPhysicalStoredEdgeLift432 d.val e hMid
    have hR1:Rphys e.1=R y:=by
      rw [←hY];exact actualPhysicalRatioExtensionOnMesh432 d.val hlarge R y hy
    have hR2:Rphys (ActualFiniteSU2OverlapU01.advance e.1 e.2)=R (y+actualAxisUnit432 e.2):=by
      rw [←hY'];exact actualPhysicalRatioExtensionOnMesh432 d.val hlarge R _ hy'
    have hh:=hRLip y (y+actualAxisUnit432 e.2)
    rw [actualUnitL1Length432,mul_one] at hh
    have hRphys:chord (Rphys e.1*(Rphys (ActualFiniteSU2OverlapU01.advance e.1 e.2))⁻¹)≤
        (4*(90/ε^4)*A):=by rw [hR1,hR2];exact hh
    have hFinal:=actualRepairAdjustedFrameEdge432 V f Rphys e Rfit
      (4*(90/ε^4)*A) (hf e he) hRphys
    have hPrice':Rfit+4*(90/ε^4)*A≤Kafter:=by
      calc
        _= Rfit+360*(ε^4)⁻¹*A0/C0:=by dsimp [A];simp [div_eq_mul_inv] <;> ring
        _≤ Kafter:=hPrice
    exact hFinal.trans hPrice'
  · intro x hx hne
    let y:=actualPhysicalClosureVertexLift432 d.val x hx
    obtain ⟨hy,hY⟩:=actualPhysicalClosureVertexLiftSpec432 d.val x hx
    have hyB:y∈B:=by
      apply (actualRectBoundaryMeshMem432 P y).2
      rcases actualIntegralInteriorOrBoundary432 P y hy with hI|hB
      · exfalso
        have hPer:periodicRectInterior432 d.val (fun j=>(y j:ℚ)):=
          ⟨0,by simpa [shiftRect432,periodShiftVector432] using hI⟩
        obtain ⟨k,hk⟩:=actualPhysicalMeshSitePeriod432 (n:=n) y
        have hIphys:periodicRectInterior432 d.val
            (actualPhysicalVertexPoint432 (actualPhysicalMeshSite432 (n:=n) y)):=by
          have hh:=periodicInteriorShift432 d.val _ k hPer
          unfold actualPhysicalVertexPoint432
          rw [hk]
          simpa [periodicPointShift432,Pi.add_apply,Int.cast_add] using hh
        rw [hY] at hIphys
        have ho:Own G x=d:=by
          unfold actualVertexOwner432
          exact (G.owner (actualPhysicalVertexPoint432 x)).unique
            (actualCellOfPointInterior432 r a originalCubes G _) hIphys
        exact hne ho
      · exact hB
    have hRy:Rphys x=R y:=by
      rw [←hY];exact actualPhysicalRatioExtensionOnMesh432 d.val hlarge R y hy
    unfold F
    rw [hRy,hReq y hyB]
    change Hframe (actualPhysicalMeshSite432 y)*(f (actualPhysicalMeshSite432 y))⁻¹*f x=_
    rw [hY]
    group

/-- Exact hGeom with the explicit original width source and fixed
dimension constants. Unlike generic receiver, no hFill or arbitrary
geometry extension premise remains: actualPositiveCellFill432 and
actualZeroCellFill432 supply the true prior correction. Native
retained-cell widths/periodic stratification still named. -/
theorem actualOriginalGeomFiniteSU2432
    (G:ActualPeriodicStratificationReceipt432 r a originalCubes)
    (U:ActualFiniteSU2OverlapU01.Config n)(a0 ε:ℝ)
    (hlarge:8*H<n)(C0:ℕ)(h0:0<C0)(κ:ℝ)(hκ:0≤κ)
    (K R:ℕ→ℝ)(C M:ℕ→ℕ)
    (hK0:∀k,0≤K k)(hR0:∀k,0≤R k)(hK:∀k,K k≤K(k+1))
    (hMargin:∀k,K k≤R k-2*ε)(hRzero:R 0≤K 1)
    (hC:∀k,0<C k)(hM:∀k,6*(C k+1)^2<M k)
    (hBig:∀k,1024*(max ((C0:ℝ)*(R k+K k)) 2)*κ≤C k)
    (hPrice:∀k,R k+360*((1/(16*(M k:ℝ)))^4)⁻¹*
      (max ((C0:ℝ)*(R k+K k)) 2)/(C0:ℝ)≤K(k+1))
    (hWidthLow:∀d:Cell,0<Rank d→Rank d≤3→
      ∀j∈active (standardRectLift432 d.val),
      (C0:ℤ)≤(standardRectLift432 d.val).hi j-(standardRectLift432 d.val).lo j)
    (hWidthHigh:∀d:Cell,0<Rank d→Rank d≤3→
      ∀j∈active (standardRectLift432 d.val),
      (actualBoundaryWidth432 (standardRectLift432 d.val) j:ℝ)≤4*κ*C0)
    (hRank:∀c:Cell,Rank c≤4)(s:Finset SU2)
    (hnet:∀u:SU2,∃v∈s,chord (u*v⁻¹)≤ε)
    (g0:Frames n Cell)(c:Cell)(hFail:¬passes (Cpx G) U c a0)
    (hOld:∀d:Cell,Rank d<Rank c→
      passes (Cpx G) (repairedReference (Cpx G) U a0 g0) d (R (Rank d))):
    ∃f∈actualOriginalPhysicalOrderedCellNet432 r a originalCubes s c,
      boundaryFit (Cpx G) (repairedReference (Cpx G) U a0 g0) c f (R (Rank c)):=by
  apply actualOriginalGeomFromPriorFills432 r a originalCubes G U a0 ε K R hK
    hMargin s hnet ?_ hRank g0 c hFail hOld
  intro V d hlt
  by_cases hd:Rank d=0
  · apply actualZeroCellFill432 r a originalCubes G V d _ _ _ hd
    simpa [hd] using hRzero
  · have hpos:0<Rank d:=Nat.pos_of_ne_zero hd
    have h3:Rank d≤3:=by omega
    exact actualPositiveCellFill432 r a originalCubes G V d hlarge hpos h3 C0
      (C (Rank d)) (M (Rank d)) h0 (hC _) (hM _) κ (K (Rank d)) (R (Rank d)) (K (Rank d+1))
      hκ (hK0 _) (hR0 _) (hWidthLow d hpos h3) (hWidthHigh d hpos h3) (hBig _) (hPrice _)


#print axioms actualPositiveCellFill432
end
end XuGap.ActualRepairRectCuts432
