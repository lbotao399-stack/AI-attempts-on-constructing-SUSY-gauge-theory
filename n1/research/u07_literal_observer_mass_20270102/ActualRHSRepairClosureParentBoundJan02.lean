import B7ActualOldRHSXiPhysicalCellDecoder432
import ActualOldNativeInjectiveLocalLift432
import ActualOldNativeParentPathLipschitz432

/-! Exact actual repair rectangle closure size from the
original computed subdivision, including wrapped cells.
This supplies the geometric part of the held hard-input
protector margin; it does not assert legality of an arbitrary
RF instruction or derivative of a Borel repair. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]
local notation "Rect"=>ActualOldRHSRectangle432 n
local notation "NS"=>XuGap.ActualNativeFaceSelectorBall851.Site n
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site n
variable (H:ℕ)(χ:NS→ℕ)(rank:Finset ℕ→ℕ)

theorem actualRHSValidPieceWidthJan02(P:Rect)(parents:Finset Rect)(Q:Rect)
    (hQ:Q∈actualOldRHSCandidatePieces432 H parents P)(i:Fin 4):
    Q.width i≤4*H:=by
  classical
  obtain ⟨ab,hab,h⟩:=Finset.mem_image.mp hQ
  rw [←h]
  unfold actualOldRHSRectPiece432
  exact (Nat.sub_le _ _).trans (Nat.le_of_lt_succ (ab.2 i).isLt)

theorem actualRHSRetainedWidthJan02(parents:Finset Rect)(Q:Rect)
    (hQ:Q∈actualOldRHSRetainedPieces432 H χ rank parents)(i:Fin 4):
    Q.width i≤4*H:=by
  classical
  obtain ⟨P,hP,h⟩:=Finset.mem_biUnion.mp hQ
  exact actualRHSValidPieceWidthJan02 H P parents Q (Finset.mem_filter.mp h).1 i

/-- Every retained rectangle in each of the actual five
descending rank passes has width≤4H in each physical axis.
This follows directly from the actual Fin(4H+1) endpoints,
regardless of which least-rank parent survives. -/
theorem actualRHSSubdivisionWidthJan02(k:ℕ)(parents:Finset Rect)(Q:Rect)
    (hQ:Q∈actualOldRHSSubdivision432 H χ rank k parents)(i:Fin 4):
    Q.width i≤4*H:=by
  induction k generalizing parents with
  | zero=>simp [actualOldRHSSubdivision432] at hQ
  | succ k ih=>
    rw [actualOldRHSSubdivision432] at hQ
    rcases Finset.mem_union.mp hQ with h|h
    · exact actualRHSRetainedWidthJan02 H χ rank _ _ h i
    · exact ih _ h

theorem actualRHSPhysicalCellsWidthJan02(C0:ℕ)(Q:Rect)
    (hQ:Q∈actualOldRHSPhysicalCells432 H χ rank C0)(i:Fin 4):
    Q.width i≤4*H:=by
  exact actualRHSSubdivisionWidthJan02 H χ rank 5 _ Q hQ i

variable {m:ℕ}[NeZero m]
local instance : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable (L:ℕ)(hn:n=L*m)

/-- Literal rectangle coordinate difference supplies a signed
canonical route between two points; both offsets in [0,4H]
give total length≤16H. The modular endpoint retains the true
cut wrap, not an invented no-winding global lift. -/
theorem actualRHSRectangleParentBoundJan02(P:Rect)(x y:PS)
    (hWidth:∀i,P.width i≤4*H)
    (hx:actualOldRHSRectInside432 P (actualOldRHSPhysicalSite432 x))
    (hy:actualOldRHSRectInside432 P (actualOldRHSPhysicalSite432 y)):
    dist (nativeCenteredParent (m:=m) L x) (nativeCenteredParent (m:=m) L y)≤(16*H:ℕ):=by
  let u:=actualOldRHSRectCoordinates432 P (actualOldRHSPhysicalSite432 x)
  let v:=actualOldRHSRectCoordinates432 P (actualOldRHSPhysicalSite432 y)
  let z:LiftVector:=fun i=>(v i:ℤ)-(u i:ℤ)
  have he:endSigned x (canonicalRoute z)=y:=by
    apply actualOldNativeCanonicalEndEq432
    intro i
    dsimp [z,u,v,actualOldRHSRectCoordinates432,actualOldRHSPhysicalSite432,actualOldNativeCoord432]
    push_cast
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    ring
  have hLen:(canonicalRoute z).length≤16*H:=by
    rw [canonicalRoute_length]
    calc
      _≤∑i:Fin 4,4*H:=Finset.sum_le_sum (fun i _=>by
        have hu:(u i:ℤ)≤(4*H:ℕ):=by exact_mod_cast (hx i).trans (hWidth i)
        have hv:(v i:ℤ)≤(4*H:ℕ):=by exact_mod_cast (hy i).trans (hWidth i)
        have hz:|z i|≤(4*H:ℕ):=by
          dsimp [z]
          rw [abs_le]
          constructor <;> omega
        rw [←Int.natCast_natAbs] at hz
        exact_mod_cast hz)
      _=16*H:=by simp;omega
  exact actualOldNativeParentReachDist432 L hn x y _ ⟨canonicalRoute z,hLen,he⟩

/-- Literal owning closure of a requested incoming link,
under the actual decoded finite cell instruction. Its own
base and every closure-link base are in that very rectangle,
hence projected parent distance≤16H. -/
theorem actualRHSPhysicalOwnerClosureParentBoundJan02(C0:ℕ)
    (h:ActualOldRHSCellGeometryReceipt432 H C0 χ rank)
    (e a:XuGap.ActualFiniteSU2OverlapU01.Link n)
    (ha:a∈(actualOldRHSPhysicalCellComplex432 H C0 χ rank h).closure
      ((actualOldRHSPhysicalCellComplex432 H C0 χ rank h).owns e)):
    dist (nativeCenteredParent (m:=m) L e.1)
      (nativeCenteredParent (m:=m) L a.1)≤(16*H:ℕ):=by
  let P:↥(actualOldRHSPhysicalCells432 H χ rank C0):=
    actualOldRHSOwnPhysicalCell432 H C0 χ rank h e
  have he:e∈actualOldRHSPhysicalClosure432 P.val:=
    (actualOldRHSPhysicalCellComplex432 H C0 χ rank h).ownedMem e
  change a∈actualOldRHSPhysicalClosure432 P.val at ha
  have hx:actualOldRHSRectInside432 P.val (actualOldRHSPhysicalSite432 e.1):=
    (Finset.mem_filter.mp he).2.1
  have hy:actualOldRHSRectInside432 P.val (actualOldRHSPhysicalSite432 a.1):=
    (Finset.mem_filter.mp ha).2.1
  exact actualRHSRectangleParentBoundJan02 H L hn P.val e.1 a.1
    (actualRHSPhysicalCellsWidthJan02 H χ rank C0 P.val P.property) hx hy

end
end Step17Source.Occupied.Marked
