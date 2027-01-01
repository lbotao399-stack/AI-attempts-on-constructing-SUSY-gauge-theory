import B7ActualOldOccupiedPhysicalOrbitReadRegister432

/-! Actual protected H orbit member at one COMMON physical
source root. Pulled root is h^-1 of that actual root, not a
fixed absolute pulled point whose physical images scatter
over the torus. Actual axial/native root offset and complete
path/guard correspondence remain true source receipts.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap ActualFiniteSU2OverlapU01
noncomputable section
variable {N M:ℕ+}{Key:Type}
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (cutC:Paper.Lattice M)

def actualOldOccupiedOrbitPulledRoot432
    (h:ActualStationaryHChannel)(r:Paper.Lattice M):Paper.Lattice M:=
  actualStationaryHSpatialInv h
    (actualOldProtectedPostRootTranslation432 (0:Paper.Lattice M) h) r

theorem actualOldOccupiedOrbitPhysicalRoot432(h:ActualStationaryHChannel)(r:Paper.Lattice M):
    actualStationaryHSpatial h (actualOldProtectedPostRootTranslation432 (0:Paper.Lattice M) h)
      (actualOldOccupiedOrbitPulledRoot432 h r)=r:=
  actualStationaryHSpatialInv_right h _ r

/-- Exact same-cut native coordinate of that pulled source
root, using centered shift only once. -/
def actualOldOccupiedOrbitPulledNativeRoot432
    (h:ActualStationaryHChannel)(r:Paper.Lattice M):Site M.val:=
  (siteEquiv M cutC).symm (actualOldOccupiedOrbitPulledRoot432 h r+
    actualCenteredCoarseShift M cutC)

theorem actualOldOccupiedOrbitPulledNativeRootEq432
    (h:ActualStationaryHChannel)(r:Paper.Lattice M):
    actualCenteredCoarseCoord M cutC
      (siteEquiv M cutC (actualOldOccupiedOrbitPulledNativeRoot432 cutC h r))=
      actualOldOccupiedOrbitPulledRoot432 h r:=by
  simp [actualOldOccupiedOrbitPulledNativeRoot432,actualCenteredCoarseCoord]

/-- The true original relative geometric path record
determines this physical root and its actual per-H member;
same root after transport is not deduced from numeric
color coefficients or a posthoc path support. -/
structure ActualOldOccupiedCoherentRootOrbit432
    (Q:ActualOldOccupiedPostOrbitRegister432 N M Key) where
  physicalRoot:Key→Paper.Lattice M
  numericRoot:∀h k,(Q.numeric h k).hull.anchor=
    actualOldOccupiedOrbitPulledNativeRoot432 cutC h (physicalRoot k)

/-- Every channel's true axial anchor transports to the one
physical root. Actual complete translated path, orbit-key
and geometric support price still come from original roster. -/
theorem actualOldOccupiedCoherentRootOrbit_eq432
    (Q:ActualOldOccupiedPostOrbitRegister432 N M Key)
    (R:ActualOldOccupiedCoherentRootOrbit432 cutC Q)(h:ActualStationaryHChannel)(k:Key):
    actualStationaryHSpatial h (actualOldProtectedPostRootTranslation432 (0:Paper.Lattice M) h)
      (actualCenteredCoarseCoord M cutC (siteEquiv M cutC (Q.numeric h k).hull.anchor))=
      R.physicalRoot k:=by
  rw [R.numericRoot,actualOldOccupiedOrbitPulledNativeRootEq432,
    actualOldOccupiedOrbitPhysicalRoot432]

end
end Step17Source.Occupied.Marked
