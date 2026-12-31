import ActualOldSignedBoxPhysicalIncident432

/-! Exact physical Box inclusion for a signed chart. Reflect/permuted
oriented start is an isometry; lower positive corner changes by
at most two physical steps, so the centered parent Box enlarges
by only four. No all-H reevaluation of tagged Q. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeOwnerFineCount851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite N.val):=nativeCoarseMetric N.val
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H" => ActualFirstSignedChannel432
local notation "F" => RegisteredFace N.val
local notation "C" => RegisteredFace M.val
def actualOldSignedInverseChannel432(h:H):H:=
  (h.1.symm,fun i=>h.2 (h.1.symm i))

theorem actualOldSignedCoordInverse432{m:ℕ}(h:H)(x:NativeSite m):
    actualOldNativeSignedCoord432 (actualOldSignedInverseChannel432 h)
      (actualOldNativeSignedCoord432 h x)=x:=by
  funext i
  by_cases hi:h.2 i <;> simp [actualOldNativeSignedCoord432,actualOldSignedInverseChannel432,hi]

theorem actualOldNativeSignedDistEq432{m:ℕ}[NeZero m](h:H)(x y:NativeSite m):
    nativeSupDist (actualOldNativeSignedCoord432 h x) (actualOldNativeSignedCoord432 h y)=
      nativeSupDist x y:=by
  apply le_antisymm (actualOldNativeSignedDistUpper432 h x y)
  simpa only [actualOldSignedCoordInverse432] using
    actualOldNativeSignedDistUpper432 (actualOldSignedInverseChannel432 h)
      (actualOldNativeSignedCoord432 h x) (actualOldNativeSignedCoord432 h y)

theorem actualOldSignedFaceLowerDistance432(cut:Paper.Lattice N)(h:H)(p:RegisteredFace N.val):
    nativeSupDist (toNativeSite (actualOldSignedNativeOrientedStart432 cut h p.1))
      (toNativeSite (actualOldSignedNativeFace432 cut h p).1)≤2:=by
  have hh:=actualOldPhysicalFaceIncidentDistance432 (actualOldSignedNativeFace432 cut h p)
    (actualOldSignedNativeOrientedStart432 cut h p.1) (actualOldSignedNativeFaceIncident432 cut h p)
  rw [dist_comm] at hh
  exact_mod_cast hh

theorem actualOldSignedPhysicalBoxPreimage432(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(h:H)
    (L R:ℕ)(hL:0<L)(hL2:2≤L)(hNM:N.val=L*M.val)(hodd:2*((L-1)/2)=L-1)
    (q:C)(p:F)(hp:actualOldSignedNativeFace432 cutF h p∈
      actualOldRegisteredFineBox432 L R (actualOldSignedNativeFace432 cutC h q)):
    p∈actualOldRegisteredFineBox432 L (R+4) q:=by
  classical
  let pS:=actualOldSignedNativeOrientedStart432 cutF h p.1
  let g:=actualOldSignedNativeFace432 cutF h p
  let qS:=actualOldSignedNativeOrientedStart432 cutC h q.1
  let f:=actualOldSignedNativeFace432 cutC h q
  have h1:nativeSupDist (nativeCenteredParent (m:=M.val) L pS)
      (nativeCenteredParent L g.1)≤2:=by
    have hh:=actualOldCenteredParentDist432 L 2 hL hNM pS g.1
      (actualOldSignedFaceLowerDistance432 cutF h p)
    exact hh.trans (by omega)
  have h2:nativeSupDist (nativeCenteredParent (m:=M.val) L g.1) (toNativeSite f.1)≤R:=
    (Finset.mem_filter.mp hp).2
  have h3:nativeSupDist (toNativeSite f.1) (toNativeSite qS)≤2:=by
    rw [nativeSupSymm]
    exact actualOldSignedFaceLowerDistance432 cutC h q
  have hh:nativeSupDist (nativeCenteredParent (m:=M.val) L pS) (toNativeSite qS)≤R+4:=by
    have h:=nativeSupTriangle (nativeCenteredParent (m:=M.val) L pS)
      (nativeCenteredParent L g.1) (toNativeSite qS)
    have h':=nativeSupTriangle (nativeCenteredParent (m:=M.val) L g.1)
      (toNativeSite f.1) (toNativeSite qS)
    omega
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  rw [←actualOldNativeSignedDistEq432 h]
  simpa [pS,qS,actualOldSignedNativeCenteredParent432 L hL hNM hodd,
    actualOldSignedNativeCoordRead432] using hh
end
end Step17Source.Occupied.Marked
