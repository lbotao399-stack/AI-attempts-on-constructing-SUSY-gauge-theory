import ActualOldNativeOriginalOwnerRankInduction432
import ActualOldNativeOriginalRepairLocalNet432

namespace XuGap.ActualRepairReferenceSchedule851
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851 ActualRepairReferenceCell851
  ActualRepairLocalNet851 ActualRepairedGaugeFrame851
noncomputable section
variable {n:ℕ}[NeZero n] {Cell:Type}

theorem actualRepairCandidateFromLowerRanks432
    (C:CellComplex (n:=n) (Cell:=Cell))(rank:Cell → ℕ)
    (owner:Site n → Cell)(vert:Cell → Set (Site n))
    (net:Cell → List (Site n → SU2))(R B:ℕ → ℝ)(ε:ℝ)
    (hMono:∀ k,B k≤B (k+1))(hPrice:∀ k,B k+2*ε≤R k)
    (hRank:∀ c x,x∈vert c → rank (owner x)≤rank c)
    (hStrict:∀ c x,x∈vert c → owner x≠c → rank (owner x)<rank c)
    (hMid:∀ c e,e∈C.closure c → C.owns e≠c → rank (C.owns e)<rank c)
    (hEnd:∀ c e,e∈C.closure c → e.1∈vert c ∧ advance e.1 e.2∈vert c)
    (hTop:∀ c,rank c≤4)
    (hNet:∀ c (g:Site n → SU2),∃ f∈net c,∀ x∈vert c,chord (g x*(f x)⁻¹)≤ε)
    (V:Config n)(c:Cell)
    (hPrior:∀ d,rank d<rank c → passes C V d (R (rank d)))
    (hAdjust:∀ k<rank c,∀ d,rank d=k → ∀ f H:Site n → SU2,
      fit C V d f (R k) → boundaryFit C V d H (B k) →
      ∃ g:Site n → SU2,fit C V d g (B (k+1))∧
      ∀ x∈vert d,owner x≠d → g x=H x):
    ∃ f∈net c,boundaryFit C V c f (R (rank c)):=by
  obtain ⟨g,hg⟩:=actualLowerAdjustedFrames432 C rank owner vert V R B
    hMono hRank hStrict hMid hEnd (rank c) (hTop c) hPrior hAdjust
  let H:=actualAssembledOwnerFrame432 owner g
  have hBnd:boundaryFit C V c H (B (rank c)):=
    actualLowerAssembledFit432 C rank owner vert V g c (B (rank c)) (hMid c) hEnd
      (fun d hd=>(hg d hd).1) (fun d hd=>(hg d hd).2)
  obtain ⟨f,hf,ha⟩:=hNet c H
  refine ⟨f,hf,?_⟩
  intro e he hOwn
  obtain ⟨hx,hy⟩:=hEnd c e he
  have hh:=approxGaugeFrameEdge V H f e ε (B (rank c)) (ha e.1 hx)
    (ha (advance e.1 e.2) hy) (hBnd e he hOwn)
  exact hh.trans (hPrice (rank c))

end
end XuGap.ActualRepairReferenceSchedule851
#print axioms XuGap.ActualRepairReferenceSchedule851.actualRepairCandidateFromLowerRanks432
