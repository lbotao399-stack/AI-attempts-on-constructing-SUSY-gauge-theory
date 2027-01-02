
import ActualOldNativeOriginalBoundaryUniformFill432
import Step05ActualOriginalBoundaryRatioFit432
import ActualOldNativeFineCenterCore432
import OriginalActualRepairDisplacementCycle851
import ActualOldNativeGraphAlignedFineReadCore432
namespace XuGap.ActualRepairRectCuts432
open ActualNativeFaceSelectorBall851 ActualRepairInstructionOrbit851
 ActualRepairCompactAngle851 ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
 ActualRepairPathCompatibility851 ActualRepairReferenceCell851 ActualRepairReferenceSchedule851
noncomputable section
variable {n:ℕ}[NeZero n]{Cell:Type}

/-- Literal integer coordinate projection to a physical original
periodic stored site. No separate fitted field or new repair law. -/
def actualRepairMeshPhysical432 (x:Index):ActualFiniteSU2OverlapU01.Site n:=
  ActualReplicaPlaquette851.fromNativeSite
    (fun j=>(x j:ZMod n))

/-- Exact geometry needed from one actual retained periodic cell.
The edge orientations, vertex owner and finite literal boundary mesh
are intrinsic to its true integer lift, not values of the gauge field. -/
structure ActualRepairOneMesh432
    (C:CellComplex (n:=n) (Cell:=Cell))(owner:ActualFiniteSU2OverlapU01.Site n  →  Cell)
    (vert:Cell  →  Set (ActualFiniteSU2OverlapU01.Site n))(c:Cell)(P:Rect) where
  lift:ActualFiniteSU2OverlapU01.Site n  →  Index
  boundary:Finset Index
  boundaryMem:∀  x,x∈boundary↔actualBoundaryVertex432 P x
  liftPhysical:∀  x,integralContains432 P x  →  lift (actualRepairMeshPhysical432 x)=x
  physicalLift:∀  x∈vert c,actualRepairMeshPhysical432 (lift x)=x
  vertexIntegral:∀  x∈vert c,integralContains432 P (lift x)
  boundaryOwner:∀  x∈vert c,owner x≠c  →  actualBoundaryVertex432 P (lift x)
  endVertex:∀  e∈C.closure c,e.1∈vert c ∧ ActualFiniteSU2OverlapU01.advance e.1 e.2∈vert c
  edgeLength:∀  e∈C.closure c,actualIntegerL1Nat432
    (lift e.1) (lift (ActualFiniteSU2OverlapU01.advance e.1 e.2))=1
  sameFacetEdge:∀  i b x y,actualBoundaryFaceVertex432 P i b x  → 
    actualBoundaryFaceVertex432 P i b y  →  actualIntegerL1Nat432 x y=1  → 
    ∃ e∈C.closure c,C.owns e≠c ∧
      ((e.1=actualRepairMeshPhysical432 x ∧ ActualFiniteSU2OverlapU01.advance e.1 e.2=actualRepairMeshPhysical432 y)∨
      (e.1=actualRepairMeshPhysical432 y ∧ ActualFiniteSU2OverlapU01.advance e.1 e.2=actualRepairMeshPhysical432 x))

/-- At dimension zero every genuine closure edge is absent: the unique
integer vertex and actual unit stored lift cannot give length one. -/
theorem actualRepairZeroMeshNoEdges432
    (C:CellComplex (n:=n) (Cell:=Cell))(owner:ActualFiniteSU2OverlapU01.Site n  →  Cell)
    (vert:Cell  →  Set (ActualFiniteSU2OverlapU01.Site n))(c:Cell)(P:Rect)
    (G:ActualRepairOneMesh432 C owner vert c P)(hdim:dim P=0):
    C.closure c=∅:=by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨hx,hy⟩:=G.endVertex e he
  have hx':=G.vertexIntegral _ hx
  have hy':=G.vertexIntegral _ hy
  have hactive:active P=∅:=Finset.card_eq_zero.mp hdim
  have hEq:G.lift e.1=G.lift (ActualFiniteSU2OverlapU01.advance e.1 e.2):=by
    funext j
    have hN:j∉active P:=by rw [hactive];simp
    simp [active] at hN
    have hW:=P.ordered j
    have hX:=hx' j
    have hY:=hy' j
    omega
  have hh:=G.edgeLength e he
  rw [hEq] at hh
  simp [actualIntegerL1Nat432] at hh

/-- The genuine local adjustment on one original integer-lift cell.
D is selected once before C0 and period; all edge and owner premises
are finite geometry, never a callback for a new gauge fit. -/
theorem actualRepairOneMeshAdjust432 (a b κ:ℝ)(ha:0≤a)(hb:0≤b)(hκ:0≤κ):
    ∃D:ℝ,1≤D∧∀ (n:ℕ) [NeZero n] (Cell:Type) (C:CellComplex (n:=n) (Cell:=Cell))
      (owner:ActualFiniteSU2OverlapU01.Site n  →  Cell)
      (vert:Cell  →  Set (ActualFiniteSU2OverlapU01.Site n))(c:Cell)(P:Rect)
      (G:ActualRepairOneMesh432 C owner vert c P)(C0:ℕ),
      0<C0  →  dim P≤3  → 
      (∀ j∈active P,(C0:ℤ)≤P.hi j-P.lo j)  → 
      (∀ j∈active P,(actualBoundaryWidth432 P j:ℝ)≤4*κ*C0)  → 
      ∀ (V:ActualFiniteSU2OverlapU01.Config n)(f H:ActualFiniteSU2OverlapU01.Site n  →  SU2),
      fit C V c f (a/C0)  →  boundaryFit C V c H (b/C0)  → 
      ∃g:ActualFiniteSU2OverlapU01.Site n  →  SU2,
        fit C V c g ((a+D)/C0) ∧ ∀ x∈vert c,owner x≠c  →  g x=H x:=by
  classical
  obtain ⟨D,hD,hFill⟩:=actualBoundaryUniformRectangleFill432 (a+b) κ (add_nonneg ha hb) hκ
  refine ⟨D,hD,?_⟩
  intro n inst Cell C owner vert c P G C0 hC0 hdim hlo hhi V f H hf hH
  by_cases hz:dim P=0
  · refine ⟨H,?_,fun _ _ _=>rfl⟩
    intro e he
    rw [actualRepairZeroMeshNoEdges432 C owner vert c P G hz] at he
    exact (Finset.notMem_empty e he).elim
  · have hm:G.boundary.Nonempty:=by
      have hpos:0<dim P:=Nat.pos_of_ne_zero hz
      obtain ⟨j,hj⟩:=Finset.card_pos.mp hpos
      exact ⟨P.lo,(G.boundaryMem P.lo).mpr ⟨j,false,hj,(fun k=>⟨le_rfl,P.ordered k⟩),rfl⟩⟩
    let ratio:Index  →  SU2:=fun x=>actualRepairFrameRatio432 f H (actualRepairMeshPhysical432 x)
    have hEdge:∀ i b' x y,actualBoundaryFaceVertex432 P i b' x  →  actualBoundaryFaceVertex432 P i b' y  → 
        actualIntegerL1Nat432 x y=1 → chord (ratio x*(ratio y)⁻¹)≤(a+b)/C0:=by
      intro i b' x y hx hy hxy
      obtain ⟨e,he,hOwn,hor⟩:=G.sameFacetEdge i b' x y hx hy hxy
      have hrel:=actualRepairRatioEdge432 V f H e (a/C0) (b/C0) (hf e he) (hH e he hOwn)
      rw [←add_div] at hrel
      rcases hor with ⟨h1,h2⟩|⟨h1,h2⟩
      · rw [h2,h1] at hrel
        exact hrel
      · rw [h2,h1] at hrel
        have hh:chord (ratio y*(ratio x)⁻¹)≤(a+b)/C0:=hrel
        have hInv:(ratio y*(ratio x)⁻¹)⁻¹=ratio x*(ratio y)⁻¹:=by group
        rwa [←hInv,chordInv]
    obtain ⟨rr,hrr,hLip⟩:=hFill P C0 hC0 hdim hlo hhi G.boundary hm
      (fun x hx=>(G.boundaryMem x).mp hx) ratio hEdge
    let R:ActualFiniteSU2OverlapU01.Site n  →  SU2:=fun x=>rr (G.lift x)
    let g:ActualFiniteSU2OverlapU01.Site n  →  SU2:=fun x=>R x*f x
    refine ⟨g,?_,?_⟩
    · intro e he
      have hrel:=hLip (G.lift e.1) (G.lift (ActualFiniteSU2OverlapU01.advance e.1 e.2))
      rw [←actualIntegerL1Cast432,G.edgeLength e he,Nat.cast_one,mul_one] at hrel
      have hh:=actualRepairAdjustedFrameEdge432 V f R e (a/C0) (D/C0) (hf e he) hrel
      simpa [g,←add_div] using hh
    · intro x hx ho
      have he:=hrr (G.lift x) ((G.boundaryMem _).mpr (G.boundaryOwner x hx ho))
      dsimp [g,R,ratio] at *
      rw [he,actualRepairFrameRatio432,G.physicalLift x hx]
      group

#print axioms actualRepairZeroMeshNoEdges432
#print axioms actualRepairOneMeshAdjust432
end
end XuGap.ActualRepairRectCuts432
