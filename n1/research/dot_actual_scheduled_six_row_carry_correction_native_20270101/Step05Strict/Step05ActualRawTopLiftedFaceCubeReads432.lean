import Step05ActualRawTopLiftedStoredRoute432

noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851
variable {n:ℕ}[NeZero n]

def rawTopLiftedPathEnd432(v:LiftVector)(p:List Step):LiftVector:=
  fun μ=>v μ+signedNet p μ

theorem rawTopLiftedPathEndPhysical432(o:Site n)(v:LiftVector)(p:List Step):
    actualRawTopHullSite432 o (rawTopLiftedPathEnd432 v p)=
      endSigned (actualRawTopHullSite432 o v) p:=by
  apply rawTopSiteCoordExt432
  intro μ
  apply (ZMod.finEquiv n).injective
  rw [rawTopHullCoord432,rawTopSignedCoordRoute432,rawTopHullCoord432]
  unfold rawTopLiftedPathEnd432
  push_cast
  ring

def actualRawTopLiftedFaceReads432(v:LiftVector)(i j:Fin 4):Finset RawTopLiftedStored432:=
  {(v,i),(v+actualRawTopLiftUnit432 i,j),(v+actualRawTopLiftUnit432 j,i),(v,j)}

def rawTopNativeFaceReads432(x:Site n)(i j:Fin 4):Finset (Link n):=
  {(x,i),(advance x i,j),(advance x j,i),(x,j)}

theorem rawTopLiftedFaceReadsPhysical432(o:Site n)(v:LiftVector)(i j:Fin 4):
    (actualRawTopLiftedFaceReads432 v i j).image (rawTopStoredPhysical432 o)=
      rawTopNativeFaceReads432 (actualRawTopHullSite432 o v) i j:=by
  simp [actualRawTopLiftedFaceReads432,rawTopNativeFaceReads432,
    rawTopStoredPhysical432,rawTopLiftedAdvance432]

def actualRawTopLiftedCubeReads432(v:LiftVector)(i j k:Fin 4):Finset RawTopLiftedStored432:=
  {(v,i),(v+actualRawTopLiftUnit432 j,i),(v+actualRawTopLiftUnit432 k,i),
   (v+actualRawTopLiftUnit432 j+actualRawTopLiftUnit432 k,i),
   (v,j),(v+actualRawTopLiftUnit432 i,j),(v+actualRawTopLiftUnit432 k,j),
   (v+actualRawTopLiftUnit432 i+actualRawTopLiftUnit432 k,j),
   (v,k),(v+actualRawTopLiftUnit432 i,k),(v+actualRawTopLiftUnit432 j,k),
   (v+actualRawTopLiftUnit432 i+actualRawTopLiftUnit432 j,k)}

def rawTopNativeCubeReads432(x:Site n)(i j k:Fin 4):Finset (Link n):=
  {(x,i),(advance x j,i),(advance x k,i),(advance (advance x j) k,i),
   (x,j),(advance x i,j),(advance x k,j),(advance (advance x i) k,j),
   (x,k),(advance x i,k),(advance x j,k),(advance (advance x i) j,k)}

theorem rawTopLiftedCubeReadsPhysical432(o:Site n)(v:LiftVector)(i j k:Fin 4):
    (actualRawTopLiftedCubeReads432 v i j k).image (rawTopStoredPhysical432 o)=
      rawTopNativeCubeReads432 (actualRawTopHullSite432 o v) i j k:=by
  simp [actualRawTopLiftedCubeReads432,rawTopNativeCubeReads432,
    rawTopStoredPhysical432,rawTopLiftedAdvance432]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopLiftedPathEndPhysical432
#print axioms Step17Source.Occupied.Marked.rawTopLiftedFaceReadsPhysical432
#print axioms Step17Source.Occupied.Marked.rawTopLiftedCubeReadsPhysical432
