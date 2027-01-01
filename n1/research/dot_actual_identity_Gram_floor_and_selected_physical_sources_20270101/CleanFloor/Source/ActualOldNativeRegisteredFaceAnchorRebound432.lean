import ActualOldNativeParentPathLipschitzRebound432
import ActualOldNativeLocalRegisteredFaceBankRebound432

/-! Actual generated registered positive face anchor belongs to a
genuine raw lifted coordinate box. Native parent distance from
the true old local root is consequently bounded by its finite
actual radius, rather than a new abstract row-anchor hypothesis. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local instance : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m

theorem actualOldNativeLiftBoxReach432(x y:Site n)(B:ℕ)(hy:y∈actualOldLocalLiftBoxSites432 x B):
    actualOldNativeReach432 x y (4*B):=by
  classical
  obtain ⟨d,_,hd⟩:=Finset.mem_image.mp hy
  let z:LiftVector:=fun j=>((d j).val:ℤ)-(B:ℤ)
  refine ⟨canonicalRoute z,?_,hd⟩
  rw [canonicalRoute_length]
  calc
    _≤∑j:Fin 4,B:=Finset.sum_le_sum (fun j _=>by
      have hh:((d j).val:ℤ)<2*(B:ℤ)+1:=by exact_mod_cast (d j).isLt
      have hn:0≤((d j).val:ℤ):=by positivity
      have hz:|z j|≤(B:ℤ):=by dsimp [z]; rw [abs_le]; omega
      rw [←Int.natCast_natAbs] at hz
      exact_mod_cast hz)
    _=4*B:=by simp

theorem actualOldNativeRegisteredFaceAnchorReach432(x:Site n)(R:ℕ)(f:RegisteredFace n)
    (hf:f∈actualOldNativeLocalRegisteredFaceBank432 x R):
    actualOldNativeReach432 x f.1 (4*(R+2)):=by
  obtain ⟨p,_,hp⟩:=Finset.mem_map.mp hf
  have he:=congrArg Prod.fst hp
  change p.val.1=f.1 at he
  rw [←he]
  apply actualOldNativeLiftBoxReach432
  exact (Finset.mem_product.mp p.property).1

theorem actualOldNativeRegisteredFaceParentAnchor432(L:ℕ)(hn:n=L*m)
    (x:Site n)(R:ℕ)(f:RegisteredFace n)(hf:f∈actualOldNativeLocalRegisteredFaceBank432 x R):
    dist (nativeCenteredParent (m:=m) L x) (nativeCenteredParent (m:=m) L f.1)≤(4*(R+2):ℕ):=
  actualOldNativeParentReachDist432 L hn x f.1 _ (actualOldNativeRegisteredFaceAnchorReach432 x R f hf)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredFaceParentAnchor432
