import ActualOldRegisteredOrdinaryInputCoreUnified432
/-! Borel actual six-row varying raw field. Ell is the actual finite
lifted canonical coefficient, M/N/out rows stay at same copied V,
and relaxed retained mask is the actual finite closed comparisons. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
 XuGap.ActualNativeCurvatureChord851 XuGap.ActualPhysicalRowPriceBinding851
 XuGap.ActualPhysicalRowsBuild851 XuGap.ActualSixPhysicalRows851
 XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCanonicalLiftPath851
open Matrix
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option quotPrecheck false
variable {Z:Type}
variable {N M:ℕ+}
local instance b1RowsBorelNW949CoarseBase : NeZero N.val:=⟨N.ne_zero⟩
local instance b1RowsBorelMW949CoarseBase : NeZero M.val:=⟨M.ne_zero⟩
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (v:ActualPhysicalRowScalars)(U:Z→Config N.val)(Ubar:Config N.val)(W:Config M.val)
variable (Q:Z→Config M.val)(cut:ℕ)
local notation "X"=>fun x:Z=>registeredOrdinaryInput S step row v (U x) Ubar W (Q x) cut
local notation "D"=>fun x:Z=>(X x).eval

/-- The same held coarse input, so its original scalar base is pointwise unchanged. -/
theorem actualOldNativeMovingRowCoarseBaseFixed432(x z:Z)(q:RegisteredFace M.val):
    coarseBase (D x) q=coarseBase (D z) q:=by
  let E:=fun q:RegisteredFace M.val=>chord (plaquetteGroup W q.1 (orderedFaceAxis q.2 0) (orderedFaceAxis q.2 1))
  let F:=fun p:RegisteredFace M.val×Fin 3=>faceK W p.1.1 (orderedFaceAxis p.1.2 0) (orderedFaceAxis p.1.2 1) p.2
  let C:=clipped row.cdout v.bc v.tc (E q)+
    (if retained v.tc v.rsel registeredFaceDistance E q then
      (∑ c:Fin 3,((registeredOutEll S step row W (cut/step.L)*ᵥ F) (q,c))^2)/2 else 0)
  have h (x:Z):coarseBase (D x) q=C:=rfl
  exact (h x).trans (h z).symm

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeMovingRowCoarseBaseFixed432
