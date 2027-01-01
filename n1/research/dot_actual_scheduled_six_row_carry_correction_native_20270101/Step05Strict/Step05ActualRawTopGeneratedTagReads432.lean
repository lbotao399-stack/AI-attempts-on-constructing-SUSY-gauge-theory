import Step05ActualRawTopOriginalShortHullBox432

noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualNativePathEdit948 XuGap.ActualNativeCurvatureChord851
variable {n:ℕ}[NeZero n]

theorem rawTopPhysicalStoredPathReadEq432(U V:Config n)(x:Site n)(p:List Step)
    (h:∀e∈rawTopPhysicalStoredPath432 x p,U e=V e):
    signedTransport U x p=signedTransport V x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    have he:=h (rawTopPhysicalStoredStep432 x s) (by simp [rawTopPhysicalStoredPath432])
    have hs:stepUnit U x s=stepUnit V x s:=by
      cases s <;> simp_all [stepUnit,rawTopPhysicalStoredStep432]
    rw [signedTransport,signedTransport,hs,ih]
    intro e he
    exact h e (by simp [rawTopPhysicalStoredPath432,he])

def rawTopPathTagLiftedReads432(p:RawTopPathCurvatureArg432):Finset RawTopLiftedStored432:=
  (rawTopLiftedStoredPath432 0 p.route).toFinset∪
    actualRawTopLiftedFaceReads432 (rawTopLiftedPathEnd432 0 p.route) p.i p.j

theorem rawTopPathTagPhysicalReads432(o:Site n)(p:RawTopPathCurvatureArg432):
    (rawTopPathTagLiftedReads432 p).image (rawTopStoredPhysical432 o)=
      (rawTopPhysicalStoredPath432 o p.route).toFinset∪
        rawTopNativeFaceReads432 (endSigned o p.route) p.i p.j:=by
  rw [rawTopPathTagLiftedReads432,Finset.image_union,rawTopLiftedFaceReadsPhysical432]
  rw [rawTopLiftedPathEndPhysical432,rawTopLiftedHullZero432]
  have hh:(rawTopLiftedStoredPath432 0 p.route).toFinset.image (rawTopStoredPhysical432 o)=
      (rawTopPhysicalStoredPath432 o p.route).toFinset:=by
    have hmap:=rawTopStoredPathPhysical432 o 0 p.route
    rw [rawTopLiftedHullZero432] at hmap
    rw [←hmap]
    ext e
    simp
  rw [hh]

theorem rawTopPathTagCurvatureGroupReadEq432(U V:Config n)(o:Site n)(p:RawTopPathCurvatureArg432)
    (h:∀e∈(rawTopPathTagLiftedReads432 p).image (rawTopStoredPhysical432 o),U e=V e):
    rawTopPathCurvatureGroup432 U o p=rawTopPathCurvatureGroup432 V o p:=by
  rw [rawTopPathTagPhysicalReads432] at h
  have hp:=rawTopPhysicalStoredPathReadEq432 U V o p.route
    (fun e he=>h e (Finset.mem_union_left _ (List.mem_toFinset.mpr he)))
  let x:=endSigned o p.route
  have h0:=h (x,p.i) (by simp [rawTopNativeFaceReads432,x])
  have h1:=h (advance x p.i,p.j) (by simp [rawTopNativeFaceReads432,x])
  have h2:=h (advance x p.j,p.i) (by simp [rawTopNativeFaceReads432,x])
  have h3:=h (x,p.j) (by simp [rawTopNativeFaceReads432,x])
  unfold rawTopPathCurvatureGroup432 rawTopPositiveSquareGroup432
  rw [hp]
  change _ * (U (x,p.i)*U (advance x p.i,p.j)*(U (advance x p.j,p.i))⁻¹*(U (x,p.j))⁻¹) * _ =
    _ * (V (x,p.i)*V (advance x p.i,p.j)*(V (advance x p.j,p.i))⁻¹*(V (x,p.j))⁻¹) * _
  rw [h0,h1,h2,h3]

def rawTopGeneratedTagLiftedReads432(p q:List Step)(h:SameLift p q):Finset RawTopLiftedStored432:=by
  classical
  exact (((rawTopAxialChainFactors432 (rawTopSameLiftChain432 p q h)).map
    rawTopCanonicalSquareTag432).filterMap id).toFinset.biUnion
      (fun t=>rawTopPathTagLiftedReads432 t.arg)

/-- The actual complete generated proof-only tag roster,
including the prefix path and true lower positive face,
controls each actual path-tag curvature value. -/
theorem rawTopGeneratedTagCurvatureReadEq432(U V:Config n)(o:Site n)(p q:List Step)
    (h:SameLift p q)(f:RawTopCanonicalSquareTag432)
    (hf:some f∈(rawTopAxialChainFactors432 (rawTopSameLiftChain432 p q h)).map
      rawTopCanonicalSquareTag432)
    (hr:∀e∈(rawTopGeneratedTagLiftedReads432 p q h).image (rawTopStoredPhysical432 o),U e=V e):
    rawTopPathCurvatureGroup432 U o f.arg=rawTopPathCurvatureGroup432 V o f.arg:=by
  classical
  apply rawTopPathTagCurvatureGroupReadEq432
  intro e he
  obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp he
  apply hr
  apply Finset.mem_image.mpr
  refine ⟨u,?_,rfl⟩
  unfold rawTopGeneratedTagLiftedReads432
  apply Finset.mem_biUnion.mpr
  refine ⟨f,?_,hu⟩
  apply List.mem_toFinset.mpr
  exact List.mem_filterMap.mpr ⟨some f,hf,rfl⟩

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopPhysicalStoredPathReadEq432
#print axioms Step17Source.Occupied.Marked.rawTopPathTagPhysicalReads432
#print axioms Step17Source.Occupied.Marked.rawTopGeneratedTagCurvatureReadEq432
