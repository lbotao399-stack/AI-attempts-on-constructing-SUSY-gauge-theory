import OriginalActualRepairLocalNet851
import OriginalActualRepairReferenceGenerated851
import OriginalActualNativeFaceSelectorBall851

/-! Original ordered reference frame nets and physical five-pass cap.
The extended native complex has virtual rank-five cells; only physical
ranks < 5 are used to fit and to own physical faces. Source candidate,
no native replay. -/
namespace XuGap.ActualCorrectedRepairReferenceNetJan02
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
  ActualNativeFaceSelectorBall851 ActualRepairLocalNet851
  ActualRepairReferenceCell851 ActualRepairReferenceSchedule851
  ActualRepairReferenceGenerated851
noncomputable section

/-- Fixed finite reference-index box around the actual anchor.
Take width 4H for original reference rectangle's complete vertices. -/
def actualReferenceIndexBoxJan02(W:ℕ):Finset Index:=by
  classical
  exact (Finset.univ:Finset (Fin 4→Fin (2*W+1))).image
    (fun t i=>(t i).val-(W:ℤ))

theorem actualReferenceIndexBoxMemJan02(W:ℕ)(x:Index)
    (hx:∀i,|(x i)|≤(W:ℤ)):x∈actualReferenceIndexBoxJan02 W:=by
  classical
  unfold actualReferenceIndexBoxJan02
  let t:Fin 4→Fin (2*W+1):=fun i=>⟨(x i+(W:ℤ)).toNat,by
    have h0:0≤x i+(W:ℤ):=by have h:-(W:ℤ)≤x i:=(abs_le.mp (hx i)).1;linarith
    have h1:x i≤(W:ℤ):=(abs_le.mp (hx i)).2
    omega⟩
  refine Finset.mem_image.mpr ⟨t,Finset.mem_univ _,?_⟩
  funext i
  change (((x i+(W:ℤ)).toNat:ℕ):ℤ)-(W:ℤ)=x i
  have h0:0≤x i+(W:ℤ):=by have h:-(W:ℤ)≤x i:=(abs_le.mp (hx i)).1;linarith
  omega

def actualReferenceExtendJan02(S:Finset Index)(G:Finset SU2)(f:↥S→↥G):Index→SU2:=
  fun x=>if hx:x∈S then (f ⟨x,hx⟩).val else 1

/-- One predetermined finite list, before physical instruction orientation.
A caller may use the same bounding list for every oriented shape. The
original orientation must map the LIST, not reorder its image Finset. -/
def actualReferenceFrameNetJan02(W:ℕ)(G:Finset SU2):List (Index→SU2):=by
  classical
  exact ((Finset.univ:Finset (↥(actualReferenceIndexBoxJan02 W)→↥G)).image
    (actualReferenceExtendJan02 (actualReferenceIndexBoxJan02 W) G)).toList

theorem actualReferenceFrameNetApproxJan02(W:ℕ)(G:Finset SU2)(eps:ℝ)
    (hG:∀u:SU2,∃v∈G,chord (u*v⁻¹)≤eps)(g:Index→SU2):
    ∃f∈actualReferenceFrameNetJan02 W G,
      ∀x:Index,(∀i,|x i|≤(W:ℤ))→chord (g x*(f x)⁻¹)≤eps:=by
  classical
  let S:=actualReferenceIndexBoxJan02 W
  have h (x:↥S):∃v:↥G,chord (g x.val*v.val⁻¹)≤eps:=by
    obtain ⟨v,hv,hc⟩:=hG (g x.val)
    exact ⟨⟨v,hv⟩,hc⟩
  choose a ha using h
  refine ⟨actualReferenceExtendJan02 S G a,?_,?_⟩
  · unfold actualReferenceFrameNetJan02
    apply Finset.mem_toList.mpr
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
  · intro x hx
    have hs:x∈S:=actualReferenceIndexBoxMemJan02 W x hx
    simpa [actualReferenceExtendJan02,hs] using ha ⟨x,hs⟩

variable {n:ℕ}[NeZero n]{Cell:Type}
variable (C:CellComplex (n:=n) (Cell:=Cell))

/-- Original scheduleFits induction needs a boundary-net fit only for
ranks actually processed. Virtual extended rank-five cells are NOT
required to fit when the original five passes are completed. -/
theorem actualScheduleFitThroughPhysicalJan02
    (U:Config n)(a:ℝ)(R:ℕ→ℝ)(ha:∀k,a≤R k)(hR:∀k,0≤R k)
    (rank:Cell→ℕ)(net:Cell→List (Site n→SU2))(K:ℕ)
    (hRank:∀ c e,e∈C.closure c → C.owns e≠c → rank (C.owns e)<rank c)
    (hGeom:∀ g:Frames n Cell,∀c,rank c<K→¬passes C U c a→
      (∀c',rank c'<rank c → passes C (repairedReference C U a g) c' (R (rank c')))→
      ∃f∈net c,boundaryFit C (repairedReference C U a g) c f (R (rank c)))
    (k:ℕ)(hk:k≤K):∀c,rank c<k →
      passes C (repairedReference C U a (scheduleFrames C U a R rank net k)) c (R (rank c)):=by
  classical
  induction k with
  | zero=>intro c hc;omega
  | succ k ih=>
    intro c hc
    let g:=scheduleFrames C U a R rank net k
    let g':=updateRank C U a R rank net k g
    change passes C (repairedReference C U a g') c (R (rank c))
    have hk':k≤K:=by omega
    by_cases hlt:rank c<k
    · obtain ⟨f,hf⟩:=ih hk' c hlt
      refine ⟨f,?_⟩
      intro e he
      have hl:rank (C.owns e)<k:=by
        by_cases h:C.owns e=c
        · simpa [h] using hlt
        · exact (hRank c e he h).trans hlt
      unfold fit at hf
      rw [lowerLinkUnchanged C U a R rank net k g e hl]
      exact hf e he
    · have hr:rank c=k:=by omega
      by_cases hpass:passes C U c a
      · obtain ⟨f,hf⟩:=passingCellFit C U a g' c hpass
        exact ⟨f,fun e he=>(hf e he).trans (ha _)⟩
      · have hcan:=hGeom g c (by omega) hpass (fun c' hc'=>ih hk' c' (by omega))
        have hfit:=firstFitGood C (repairedReference C U a g) c (R (rank c)) (net c) hcan
        have hg:g' c=firstFit C (repairedReference C U a g) c (R (rank c)) (net c):=by
          simp [g',updateRank,hr]
        refine ⟨g' c,?_⟩
        intro e he
        by_cases h:C.owns e=c
        · exact failedAssignedFit C U a (R (rank c)) g' c (hR _) hpass e h
        · have hl:rank (C.owns e)<k:=by have hh:=hRank c e he h;omega
          rw [lowerLinkUnchanged C U a R rank net k g e hl,hg]
          exact hfit e he h

/-- Physical face rank is sufficient. No arbitrary conclusion about
virtual cells after the original K passes. -/
theorem actualGeneratedPhysicalFaceCapJan02
    (U:Config n)(a:ℝ)(R:ℕ→ℝ)(ha:∀k,a≤R k)(hR:∀k,0≤R k)
    (rank:Cell→ℕ)(net:Cell→List (Site n→SU2))(K:ℕ)
    (hRank:∀ c e,e∈C.closure c → C.owns e≠c → rank (C.owns e)<rank c)
    (hGeom:∀g:Frames n Cell,∀c,rank c<K→¬passes C U c a→
      (∀c',rank c'<rank c → passes C (repairedReference C U a g) c' (R (rank c')))→
      ∃f∈net c,boundaryFit C (repairedReference C U a g) c f (R (rank c)))
    (eta:ℝ)(hEta:∀k<K,4*R k≤eta)(x:Site n)(j i:Fin 4)
    (hFace:rank (C.faceCell x j i)<K):
    chord (plaquetteGroup (generatedReference C U a R rank net K) x j i)≤eta:=by
  have hfit:=actualScheduleFitThroughPhysicalJan02 C U a R ha hR rank net K hRank hGeom K (le_refl K) _ hFace
  exact (actualCellFitPlaquette C (generatedReference C U a R rank net K)
    (R (rank (C.faceCell x j i))) x j i hfit).trans (hEta _ hFace)

end
end XuGap.ActualCorrectedRepairReferenceNetJan02
