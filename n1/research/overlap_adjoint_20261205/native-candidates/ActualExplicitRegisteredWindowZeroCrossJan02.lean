import ActualExplicitGlobalBranchRegistryJan02
import OriginalActualOrdinaryProjectedComponentWindow851
import XuGap.OriginalActualJoinedCovariance944

/-! No independent Gaussian approximation: distinct actual
component supports include each full used window (also explicit
Z operands). Direct zero cross entry of original symmetrized
principal-inverse covariance. Source candidate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualOrdinaryProjectedComponentWindow851
noncomputable section
variable {N M:ℕ+}{I RR V:Type}
  [Fintype I][DecidableEq I][Fintype RR]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (w:Windows I (Link N.val×Fin 3))(A:Rows (Link N.val×Fin 3) RR)
variable (D:V→ActualOrdinaryDecoratedRead N.val M.val)(L:ℕ)
variable (raw:V→Finset (Link N.val))(zRead:V→Finset I)
local notation "U" v=>actualOldComponentCoordinates432 w (raw v) (zRead v)

/-- Both the full patch and the coordinate's own location are
in the original projected support of this actual owner. The
hWindow premise is exactly the explicit global branch base
windowReads union, not an extra physical decay condition. -/
theorem actualExplicitOwnerUsedPatchSiteJan02
    (hWindow:∀v i,i∈U v→∀g∈w.patch i,g.1.1∈(D v).windowReads)
    (v:V)(i:I)(hi:i∈U v)(g:Link N.val×Fin 3)(hg:g∈w.patch i):
    nativeCenteredParent (m:=M.val) L g.1.1∈ordinaryOutputCompleteSupport L (D v):=by
  apply ordinaryProjectedFineReadMem
  have hs:=hWindow v i hi g hg
  simp [ordinaryFineCompleteSupport,hs]

/-- No need to assign *unused* Gaussian coordinates to a
fictitious physical owner. For any two genuine used coordinates
from disjoint actual supports the covariance entry is exactly zero. -/
theorem actualExplicitDisjointUsedCovZeroJan02
    (hWindow:∀v i,i∈U v→∀g∈w.patch i,g.1.1∈(D v).windowReads)
    (v q:V)(i j:I)(hi:i∈U v)(hj:j∈U q)
    (hsep:Disjoint (ordinaryOutputCompleteSupport L (D v))
      (ordinaryOutputCompleteSupport L (D q))):w.cov A i j=0:=by
  have hn₁:w.loc j∉w.patch i:=by
    intro h
    exact Finset.disjoint_left.mp hsep
      (actualExplicitOwnerUsedPatchSiteJan02 w D L raw zRead hWindow v i hi (w.loc j) h)
      (actualExplicitOwnerUsedPatchSiteJan02 w D L raw zRead hWindow q j hj (w.loc j) (w.center j))
  have hn₂:w.loc i∉w.patch j:=by
    intro h
    exact Finset.disjoint_left.mp hsep
      (actualExplicitOwnerUsedPatchSiteJan02 w D L raw zRead hWindow v i hi (w.loc i) (w.center i))
      (actualExplicitOwnerUsedPatchSiteJan02 w D L raw zRead hWindow q j hj (w.loc i) h)
  simp [Windows.cov,Windows.entry,hn₁,hn₂]

/-- Source-level exact patch-union membership used in the
actual global branch decorated base before the graph. -/
theorem actualExplicitUsedWindowUnionMemberJan02(v:V)(i:I)(hi:i∈U v)
    (g:Link N.val×Fin 3)(hg:g∈w.patch i):
    g.1.1∈((U v).biUnion w.patch).image (fun a=>a.1.1):=by
  exact Finset.mem_image.mpr ⟨g,Finset.mem_biUnion.mpr ⟨i,hi,hg⟩,rfl⟩

end
end Step17Source.Occupied.Marked
