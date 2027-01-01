import B7ActualOldRatioNestedGramRead432
import B7ActualOldAffineProjectedPrimitivePacketClosure432

/-! Literal linear ratio dependency uses A * (-Rtilde^T j) + j,
not proof-only global inverse used in its smallness estimate.
Same structural Gram-neighbor and own-window registry.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedAffineMask851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualPhysicalWindowResidual851
noncomputable section
variable {N M:ℕ+}{I J Seed:Type}[Fintype I][Nonempty I][DecidableEq I]
  [Fintype J][DecidableEq J][Fintype Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
variable (cutC:Paper.Lattice M)(R:ℕ)(sites:Seed→Finset (NativeSite M.val))
  (r:ℝ)(tree:Link N.val→Bool)(tc rsel:ℝ)
local notation "Col"=>ActualOldFineCol432 N.val
local notation "AP"=>ActualOldAffineReadPacket432 N M
local notation "Nbr"=>actualOldAffineGramNeighborRoster432 T R sites r tree
local notation "Win"=>actualOldReversePhysicalAllWindows432 (N:=N) step.L r

theorem actualOldLinearNestedColumnsExact432(loc:J↪Col)(i:J):
    actualOldRatioFullNestedColumns432 T R sites r tree loc (.linear i)=Nbr (loc i):=by
  classical
  unfold actualOldRatioFullNestedColumns432 ratioFullReads actualOldRatioLeftGramPositions432
  simp [actualOldAffineGramNeighborRoster432]

/-- Same actual padded-window packet underlying
actualOldAffinePaddedColumnFullCurrent432. Pure source columns
are not added Used coordinates. -/
def actualOldLinearRatioOwnColumnAffine432(q:Col):AP:=
  actualOldAffinePacketUnion432
    {columns:=Win.patch q}
    (actualOldAffinePacketBiUnion432 (Win.patch q)
      (actualOldAffineWindowPrimitive432 T cutC R sites r tree tc rsel))

/-- Exact original nested finite potential affine packet,
excluding genuine separately registered extra tests and the
one explicit active linear endpoint. Includes selected
Gram identity center and each neighbor's own mean window. -/
def actualOldLinearRatioAffineSource432(q:Col):AP:=
  actualOldAffinePacketUnion432 {columns:=Nbr q}
    (actualOldAffinePacketBiUnion432 (Nbr q)
      (actualOldLinearRatioOwnColumnAffine432 T cutC R sites r tree tc rsel))

theorem actualOldLinearRatioProjectedPacketExact432(q:Col):
    actualOldAffineProjectedPacket432 T
      (actualOldLinearRatioAffineSource432 T cutC R sites r tree tc rsel q)=
    actualOldAffineProjectedPacket432 T ({columns:=Nbr q}:AP) ∪
      (Nbr q).biUnion (fun k=>actualOldAffineProjectedPacket432 T
        (actualOldLinearRatioOwnColumnAffine432 T cutC R sites r tree tc rsel k)):=by
  unfold actualOldLinearRatioAffineSource432
  rw [actualOldAffineProjectedPacketUnion432,actualOldAffineProjectedPacketBiUnion432]

theorem actualOldLinearRatioProjectedOwnColumnExact432(q:Col):
    actualOldAffineProjectedPacket432 T
      (actualOldLinearRatioOwnColumnAffine432 T cutC R sites r tree tc rsel q)=
    actualOldAffineProjectedPacket432 T ({columns:=Win.patch q}:AP) ∪
      (Win.patch q).biUnion (fun k=>actualOldAffineProjectedPacket432 T
        (actualOldAffineWindowPrimitive432 T cutC R sites r tree tc rsel k)):=by
  unfold actualOldLinearRatioOwnColumnAffine432
  rw [actualOldAffineProjectedPacketUnion432,actualOldAffineProjectedPacketBiUnion432]

/-- The complete physical affine part of the actual linear
root packet has radius B+C: each actual structural Gram
neighbor is at B, and its primitive/own-window projected
packet at C. The original raw/held/selector/remote additional
queries require their own true receipt. -/
theorem actualOldLinearRatioProjectedRadius432
    (anchor:Col→NativeSite M.val)(B C:ℕ)
    (hNbr:∀q k,k∈Nbr q→nativeSupDist (anchor q) (anchor k)≤B)
    (hNbrRead:∀q x,x∈actualOldAffineProjectedPacket432 T ({columns:=Nbr q}:AP)→
      nativeSupDist (anchor q) x≤B+C)
    (hOwn:∀k x,x∈actualOldAffineProjectedPacket432 T
      (actualOldLinearRatioOwnColumnAffine432 T cutC R sites r tree tc rsel k)→
        nativeSupDist (anchor k) x≤C)
    (q:Col)(x:NativeSite M.val)
    (hx:x∈actualOldAffineProjectedPacket432 T
      (actualOldLinearRatioAffineSource432 T cutC R sites r tree tc rsel q)):
    nativeSupDist (anchor q) x≤B+C:=by
  rw [actualOldLinearRatioProjectedPacketExact432] at hx
  rcases Finset.mem_union.mp hx with hx|hx
  · exact hNbrRead q x hx
  · obtain ⟨k,hk,hx⟩:=Finset.mem_biUnion.mp hx
    exact (nativeSupTriangle (anchor q) (anchor k) x).trans
      (Nat.add_le_add (hNbr q k hk) (hOwn k x hx))

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldLinearRatioProjectedRadius432
