import OriginalActualGeneratedAffineMask851
import OriginalActualOwnerNativeAnchorAffineBind851
import Mathlib.Tactic

/-! Exact selected affine rows of original six fine / three noise
coordinates in the true generated H2 owner's physical anchor roster.
The mask is obtained from the real complete possible-link lists;
there is no free hNoInner for these generated inputs. -/
namespace XuGap.ActualGeneratedAffineSource851
open ActualGeneratedAffineMask851 ActualGeneratedSeedGeometry851
 ActualOwnerNativeAnchorAffineBind851 ActualSixPhysicalRows851
 ActualInnerUnionReserve851 NativeSchwartz ActualFiniteSU2OverlapU01
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local instance (m:ℕ)[NeZero m]:PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable {Seed F B H:Type}[Fintype Seed][Fintype F][Fintype B]

omit [Fintype F] [Fintype B] in
theorem actualGeneratedPhysicalNoInner (sites:Seed→Finset (NativeSite m))(L:ℕ)(r b:ℝ)
    (hb:2*r≤10*r-b)(tree:Link n→Bool)
    (fine:H→F→NativeSite m)(noise:H→B→NativeSite m)
    (potF:H→F→Finset (Link n))(potB:H→B→Finset (Link n))
    (hF:∀ h p e,e∈potF h p→dist (fine h p) (nativeCenteredParent (m:=m) L e.1)≤b)
    (hB:∀ h p e,e∈potB h p→dist (noise h p) (nativeCenteredParent (m:=m) L e.1)≤b)
    (C0:originalFullSeedComponent851 sites r)(h:H)(p:InputRow F B)
    (hInner:actualInnerUnionMask sites r C0 (physicalAffineAnchor (fine h) (noise h) p)=true):
    physicalAffineSelected
      (actualGeneratedSelectedRow sites L r tree (potF h))
      (actualGeneratedSelectedRow sites L r tree (potB h)) p=false:=by
  cases p with
  | inl q=>
    exact actualSelectedNoInner sites L r b hb tree (potF h) (fine h)
      (fun p e he=>hF h p e he) C0 q.1 hInner
  | inr q=>
    exact actualSelectedNoInner sites L r b hb tree (potB h) (noise h)
      (fun p e he=>hB h p e he) C0 q.1 hInner

end
end XuGap.ActualGeneratedAffineSource851
#print axioms XuGap.ActualGeneratedAffineSource851.actualGeneratedPhysicalNoInner
