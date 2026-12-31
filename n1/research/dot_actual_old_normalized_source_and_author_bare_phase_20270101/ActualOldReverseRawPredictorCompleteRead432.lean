import ActualOldReverseRawTaggedPredictor432
import ActualOldReverseLikelihoodCompleteReadEq432
import OriginalActualNativeGroupedPathPrice851

/-! Actual complete raw physical query support of original moving
tagged predictor. All possible root/pair/axial and eligibility
reads, including negative selection outcomes, and every actual
connector sample. Equality on these true stored keys preserves
numerical Q and actual likelihood, not just successful branches.
Source-only. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
 ActualNativeSignedPathStokes948 ActualNativeGroupedPathPrice851
 ActualU1GaugeAdmissionU01 ActualNativeCurvatureChord851
 ActualPredictorTrueMean851
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type*}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n)(m:=m)(Patch:=Patch)(Order:=Order)
  (TagA:=TagA)(TagB:=TagB)(Box:=Box)(Edge:=Edge)(Face:=Face) JN)

def rawFrameTestReads432(y:Site m):Finset (Link n):=by
  classical
  exact (Finset.univ.biUnion (fun i:Patch=>Finset.univ.biUnion
    (fun σ:Order=>(actualRouteReads (G.site y (G.root y)) (G.rootPath y i σ)).toFinset)))∪
    (Finset.univ.biUnion (fun i:Patch=>Finset.univ.biUnion (fun j:Patch=>Finset.univ.biUnion
      (fun o:Order=>(actualRouteReads (G.site y i) (G.pairPath y i j o)).toFinset))))

def rawFrameAxialReads432(y:Site m):Finset (Link n):=by
  classical
  exact Finset.univ.biUnion (fun a:TagA=>Finset.univ.biUnion
    (fun i:Patch=>(actualRouteReads (G.axialRoot y a) (G.axialPath y a i)).toFinset))

def rawFacePhysicalReads432(p:Site n×Fin 4×Fin 4):Finset (Link n):=
  {(p.1,p.2.1),(advance p.1 p.2.1,p.2.2),
    (advance p.1 p.2.2,p.2.1),(p.1,p.2.2)}

def rawFrameEligibilityReads432(y:Site m):Finset (Link n):=by
  classical
  exact (Finset.univ.image (fun e:Edge=>(G.site y (G.edgeStart y e),G.edgeAxis y e)))∪
    (Finset.univ.biUnion (fun p:Face=>rawFacePhysicalReads432 (G.face y p)))

def rawFrameCompleteReads432(y:Site m):Finset (Link n):=
  rawFrameTestReads432 G y∪rawFrameAxialReads432 G y∪rawFrameEligibilityReads432 G y

def rawBondCompleteReads432(e:Link m):Finset (Link n):=by
  classical
  exact rawFrameCompleteReads432 G e.1∪rawFrameCompleteReads432 G (advance e.1 e.2)∪
    (Finset.univ.biUnion (fun b:TagB=>(actualRouteReads (G.site e.1 (G.sampleLeft e b))
      (List.replicate G.L (.inl e.2))).toFinset))

/-- Exact complete site row data equality, every possible
tested candidate path and every eligibility factor retained. -/
theorem rawFramePhysicalDataEq432 (U V:Config n)(y:Site m)
    (h:∀e∈rawFrameCompleteReads432 G y,U e=V e):
    rawPair432 G U y=rawPair432 G V y ∧
    rawRoot432 G U y=rawRoot432 G V y ∧
    (∀a i,rawAxial432 G U y a i=rawAxial432 G V y a i)∧
    (∀a,rawSiteEligible432 G U y a↔rawSiteEligible432 G V y a):=by
  classical
  have hPair:rawPair432 G U y=rawPair432 G V y:=by
    funext i j o
    apply actualTransportReads
    intro e he
    apply h e
    simp only [rawFrameCompleteReads432,rawFrameTestReads432,Finset.mem_union]
    exact Or.inl (Or.inl (Or.inr (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨o,Finset.mem_univ _,List.mem_toFinset.mpr he⟩⟩⟩)))
  have hRoot:rawRoot432 G U y=rawRoot432 G V y:=by
    funext i σ
    apply actualTransportReads
    intro e he
    apply h e
    simp only [rawFrameCompleteReads432,rawFrameTestReads432,Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨σ,Finset.mem_univ _,List.mem_toFinset.mpr he⟩⟩)))
  have hAx:∀a i,signedTransport U (G.axialRoot y a) (G.axialPath y a i)=
      signedTransport V (G.axialRoot y a) (G.axialPath y a i):=by
    intro a i
    apply actualTransportReads
    intro e he
    apply h e
    simp only [rawFrameCompleteReads432,rawFrameAxialReads432,Finset.mem_union]
    exact Or.inl (Or.inr (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,List.mem_toFinset.mpr he⟩⟩))
  have hAxial:∀a i,rawAxial432 G U y a i=rawAxial432 G V y a i:=by
    intro a i
    unfold rawAxial432
    simp only [hAx]
  have hEdge:∀e:Edge,U (G.site y (G.edgeStart y e),G.edgeAxis y e)=
      V (G.site y (G.edgeStart y e),G.edgeAxis y e):=by
    intro e
    apply h
    simp only [rawFrameCompleteReads432,rawFrameEligibilityReads432,Finset.mem_union]
    exact Or.inr (Or.inl (Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩))
  have hFace:∀p:Face,plaquetteGroup U (G.face y p).1 (G.face y p).2.1 (G.face y p).2.2=
      plaquetteGroup V (G.face y p).1 (G.face y p).2.1 (G.face y p).2.2:=by
    intro p
    have he:∀e∈rawFacePhysicalReads432 (G.face y p),U e=V e:=by
      intro e he
      apply h
      simp only [rawFrameCompleteReads432,rawFrameEligibilityReads432,Finset.mem_union]
      exact Or.inr (Or.inr (Finset.mem_biUnion.mpr ⟨p,Finset.mem_univ _,he⟩))
    unfold plaquetteGroup
    rw [he _ (by simp [rawFacePhysicalReads432]),he _ (by simp [rawFacePhysicalReads432]),
      he _ (by simp [rawFacePhysicalReads432]),he _ (by simp [rawFacePhysicalReads432])]
  refine ⟨hPair,hRoot,hAxial,?_⟩
  intro a
  simp only [rawSiteEligible432,hAxial,hEdge,hFace]

theorem rawFrameSelectedEq432(U V:Config n)(a:Site m→TagA)(y:Site m)
    (h:∀e∈rawFrameCompleteReads432 G y,U e=V e):
    (rawSiteOK432 G U y↔rawSiteOK432 G V y)∧
      (∀i,rawSelectedFrame432 G U a y i=rawSelectedFrame432 G V a y i)∧
      (∀i,rawSiteEligible432 G U y i↔rawSiteEligible432 G V y i):=by
  classical
  obtain ⟨hPair,hRoot,hAx,hElig⟩:=rawFramePhysicalDataEq432 G U V y h
  have hOK:rawSiteOK432 G U y↔rawSiteOK432 G V y:=by
    simp only [rawSiteOK432,hPair,hRoot]
  have hMin:rawRootedMin432 G U y=rawRootedMin432 G V y:=by
    unfold rawRootedMin432
    rw [hPair]
  refine ⟨hOK,?_,hElig⟩
  intro i
  unfold rawSelectedFrame432
  by_cases hh:rawSiteOK432 G U y
  · simp [hh,hOK.mp hh,hMin]
  · have hv:¬rawSiteOK432 G V y:=fun hv=>hh (hOK.mpr hv)
    simp [hh,hv,hAx]

theorem rawBondPhysicalDataEq432(U V:Config n)(a:Site m→TagA)(e:Link m)
    (h:∀l∈rawBondCompleteReads432 G e,U l=V l):
    rawConnector432 G U a e=rawConnector432 G V a e:=by
  classical
  have hL:∀l∈rawFrameCompleteReads432 G e.1,U l=V l:=fun l hl=>
    h l (by simp [rawBondCompleteReads432,hl])
  have hR:∀l∈rawFrameCompleteReads432 G (advance e.1 e.2),U l=V l:=fun l hl=>
    h l (by simp [rawBondCompleteReads432,hl])
  funext b
  have hC:signedTransport U (G.site e.1 (G.sampleLeft e b)) (List.replicate G.L (.inl e.2))=
      signedTransport V (G.site e.1 (G.sampleLeft e b)) (List.replicate G.L (.inl e.2)):=by
    apply actualTransportReads
    intro l hl
    apply h
    simp only [rawBondCompleteReads432,Finset.mem_union]
    exact Or.inr (Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,List.mem_toFinset.mpr hl⟩)
  unfold rawConnector432
  rw [(rawFrameSelectedEq432 G U V a e.1 hL).2.1 _,hC,
    (rawFrameSelectedEq432 G U V a (advance e.1 e.2) hR).2.1 _]

theorem rawBondAndLikelihoodReadEq432(U V:Config n)(a:Site m→TagA)(b:Link m→TagB)
    (hδ:G.δQ≤1)(e:Link m)(h:∀l∈rawBondCompleteReads432 G e,U l=V l):
    rawSelectedBond432 G U a b hδ e=rawSelectedBond432 G V a b hδ e ∧
    actualOldBondRelativeLikelihood432 JN (fun (_:Unit)=>rawBondOK432 G) G.decode () U a e (b e)=
      actualOldBondRelativeLikelihood432 JN (fun (_:Unit)=>rawBondOK432 G) G.decode () V a e (b e):=by
  classical
  have hC:=rawBondPhysicalDataEq432 G U V a e h
  have hAvg:rawBondAverage432 G U a e=rawBondAverage432 G V a e:=by
    unfold rawBondAverage432
    rw [hC]
  have hOK:rawBondOK432 G U a e↔rawBondOK432 G V a e:=by simp [rawBondOK432,hAvg]
  constructor
  · unfold rawSelectedBond432
    by_cases hh:rawBondOK432 G U a e
    · rw [dif_pos hh,dif_pos (hOK.mp hh)]
      simp [hAvg]
    · have hv:¬rawBondOK432 G V a e:=fun hv=>hh (hOK.mpr hv)
      rw [dif_neg hh,dif_neg hv,hC]
  · exact actualOldBondRelativeLikelihood_read_eq432 JN (fun (_:Unit)=>rawBondOK432 G)
      G.decode () () U V a a e (b e) hOK

theorem rawSiteLikelihoodReadEq432(U V:Config n)(a:Site m→TagA)(y:Site m)
    (h:∀l∈rawFrameCompleteReads432 G y,U l=V l):
    actualOldSiteRelativeLikelihood432 (fun (_:Unit)=>rawSiteOK432 G)
      (fun (_:Unit)=>rawSiteEligible432 G) () U y (a y)=
      actualOldSiteRelativeLikelihood432 (fun (_:Unit)=>rawSiteOK432 G)
      (fun (_:Unit)=>rawSiteEligible432 G) () V y (a y):=
  actualOldSiteRelativeLikelihood_read_eq432 (fun (_:Unit)=>rawSiteOK432 G)
    (fun (_:Unit)=>rawSiteEligible432 G) () () U V y (a y)
    (rawFrameSelectedEq432 G U V a y h).1 (rawFrameSelectedEq432 G U V a y h).2.2
/-- Complete raw physical read list of the literal H1 key.
One site likelihood or one positive bond likelihood with its
actual endpoint site tables and full sample stencil. -/
def rawLikelihoodCompleteReads432(key:ActualOldReverseLikelihoodKey432 m):Finset (Link n):=
  let y:=actualOldLikelihoodStoredSite432 key.1
  match key.2 with
  | none=>rawFrameCompleteReads432 G y
  | some μ=>rawBondCompleteReads432 G (y,μ)

theorem rawReverseLikelihoodCompleteReadEq432(U V:Config n)
    (a:Site m→TagA)(b:Link m→TagB)(hδ:G.δQ≤1)
    (key:ActualOldReverseLikelihoodKey432 m)
    (h:∀e∈rawLikelihoodCompleteReads432 G key,U e=V e):
    rawReverseLikelihood432 G U a b key=rawReverseLikelihood432 G V a b key:=by
  rcases key with ⟨y,k⟩
  cases k with
  | none=>
    exact rawSiteLikelihoodReadEq432 G U V a (actualOldLikelihoodStoredSite432 y) h
  | some μ=>
    exact (rawBondAndLikelihoodReadEq432 G U V a b hδ
      (actualOldLikelihoodStoredSite432 y,μ) h).2
end
end XuGap.ActualOldReverseRawTaggedPredictor432
