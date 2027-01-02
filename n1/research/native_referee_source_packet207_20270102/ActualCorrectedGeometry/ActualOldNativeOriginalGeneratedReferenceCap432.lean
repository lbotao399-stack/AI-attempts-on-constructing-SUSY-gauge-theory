import ActualOldNativeScheduledPairBorel432
import OriginalActualRepairPathCompatibility851
import Mathlib.Tactic
namespace XuGap.ActualRepairedGaugeFrame851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
 ActualNativeSignedRootedPredictor851 ActualNativeSignedPathStokes948
 ActualRepairPathCompatibility851 ActualNativeCurvatureChord851
noncomputable section
variable {n:ℕ}[NeZero n]

theorem gaugeFrameStep (g:Site n→SU2)(U:Config n)(x:Site n)(s:Step):
    stepUnit (gaugeFrame g U) x s =
       g x*stepUnit U x s*(g (stepEnd x s))⁻¹:=by
  cases s with
  | inl j=>rfl
  | inr j=>
    simp only [stepUnit,stepEnd,gaugeFrame,advance_retreat]
    group

theorem gaugeFrameRoute (g:Site n→SU2)(U:Config n)(x:Site n)(p:List Step):
    signedTransport (gaugeFrame g U) x p =
      g x*signedTransport U x p*(g (endSigned x p))⁻¹:=by
  induction p generalizing x with
  | nil=>simp [signedTransport,endSigned]
  | cons s p ih=>
    simp only [signedTransport,endSigned,gaugeFrameStep,ih]
    group

theorem plaquetteRouteEnd (x:Site n)(j i:Fin 4):
    endSigned x (physicalPlaquetteRoute j i)=x:=by
  unfold physicalPlaquetteRoute
  simp only [endSigned,stepEnd]
  rw [ActualNativeAdditiveAxialCurl851.advance_comm x j i,retreat_advance,retreat_advance]

theorem gaugeFramePlaquetteChord (g:Site n→SU2)(U:Config n)(x:Site n)(j i:Fin 4):
    chord (plaquetteGroup (gaugeFrame g U) x j i)=chord (plaquetteGroup U x j i):=by
  rw [←actualPlaquetteTransport,←actualPlaquetteTransport,gaugeFrameRoute,plaquetteRouteEnd,chordConj]

theorem gaugeFrameRootRoute (g:Site n→SU2)(U:Config n)(x:Site n)(p:List Step)
    (h1:g x=1)(h2:g (endSigned x p)=1):
    signedTransport (gaugeFrame g U) x p=signedTransport U x p:=by
  simp only [gaugeFrameRoute,h1,h2,one_mul,inv_one,mul_one]

end
end XuGap.ActualRepairedGaugeFrame851
#print axioms XuGap.ActualRepairedGaugeFrame851.gaugeFrameStep
#print axioms XuGap.ActualRepairedGaugeFrame851.gaugeFrameRoute
#print axioms XuGap.ActualRepairedGaugeFrame851.gaugeFramePlaquetteChord
#print axioms XuGap.ActualRepairedGaugeFrame851.gaugeFrameRootRoute

namespace XuGap.ActualRepairReferenceCell851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
 ActualRepairPathCompatibility851 ActualRepairedGaugeFrame851
 ActualNativeCurvatureChord851 ActualRepairClippedField851 ActualNativeQuaternionChord851
noncomputable section
variable {n:ℕ}[NeZero n] {Cell:Type}

variable (C:CellComplex (n := n) (Cell := Cell))

theorem passingCellRaw (U:Config n)(a:ℝ)(g:Cell→Site n→SU2)(c:Cell)
    (h:passes C U c a)(e:Link n)(he:e∈C.closure c):
    repairedReference C U a g e=U e:=by
  classical
  unfold repairedReference
  rw [if_pos (passOwner C U c a h e he)]

theorem passingCellFit (U:Config n)(a:ℝ)(g:Cell→Site n→SU2)(c:Cell)
    (h:passes C U c a):passes C (repairedReference C U a g) c a:=by
  obtain ⟨f,hf⟩:=h
  refine ⟨f,?_⟩
  intro e he
  rw [passingCellRaw C U a g c ⟨f,hf⟩ e he]
  exact hf e he

theorem failedAssignedFit (U:Config n)(a R:ℝ)(g:Cell→Site n→SU2)(c:Cell)
    (hR:0≤R)(hc:¬passes C U c a)(e:Link n)(he:C.owns e=c):
    chord (g c e.1*repairedReference C U a g e*(g c (advance e.1 e.2))⁻¹)≤R:=by
  classical
  unfold repairedReference
  rw [he,if_neg hc]
  have heq:g c e.1*((g c e.1)⁻¹*g c (advance e.1 e.2))*(g c (advance e.1 e.2))⁻¹=1:=by group
  rw [heq]
  have hz:chord (1:SU2)=0:=by
    unfold chord traceReal
    rw [show fundamental (1:SU2)=(1:Mat2) from rfl]
    norm_num [Matrix.trace,Fin.sum_univ_two]
  simpa only [hz] using hR

theorem repairedWholeCellFit (U:Config n)(a R:ℝ)(g:Cell→Site n→SU2)
    (ha:a≤R)(hR:0≤R)
    (hBoundary:∀c,¬passes C U c a→∀ e∈C.closure c,C.owns e≠c→
      chord (g c e.1*repairedReference C U a g e*(g c (advance e.1 e.2))⁻¹)≤R)
    (c:Cell):passes C (repairedReference C U a g) c R:=by
  classical
  by_cases hc:passes C U c a
  · obtain ⟨f,hf⟩:=passingCellFit C U a g c hc
    exact ⟨f,fun e he=>(hf e he).trans ha⟩
  · refine ⟨g c,?_⟩
    intro e he
    by_cases h:C.owns e=c
    · exact failedAssignedFit C U a R g c hR hc e h
    · exact hBoundary c hc e he h

theorem repairedReferencePlaquette (U:Config n)(a R:ℝ)(g:Cell→Site n→SU2)
    (ha:a≤R)(hR:0≤R)
    (hBoundary:∀c,¬passes C U c a→∀ e∈C.closure c,C.owns e≠c→
      chord (g c e.1*repairedReference C U a g e*(g c (advance e.1 e.2))⁻¹)≤R)
    (x:Site n)(j i:Fin 4):
    chord (plaquetteGroup (repairedReference C U a g) x j i)≤4*R:=by
  by_cases hji:j=i
  · subst i
    have hP:plaquetteGroup (repairedReference C U a g) x j j=1:=by
      unfold plaquetteGroup
      group
    rw [hP]
    have hOne:chord (1:SU2)=0:=by
      unfold chord traceReal
      rw [show fundamental (1:SU2)=(1:Mat2) from rfl]
      norm_num [Matrix.trace,Fin.sum_univ_two]
    rw [hOne]
    linarith
  let c:=C.faceCell x j i
  obtain ⟨f,hf⟩:=repairedWholeCellFit C U a R g ha hR hBoundary c
  rcases C.faceWhole x j i hji with ⟨h1,h2,h3,h4⟩
  have h1':chord (gaugeFrame f (repairedReference C U a g) (x,j))≤R:=hf _ h1
  have h2':chord (gaugeFrame f (repairedReference C U a g) (advance x j,i))≤R:=hf _ h2
  have h3':chord (gaugeFrame f (repairedReference C U a g) (advance x i,j))≤R:=hf _ h3
  have h4':chord (gaugeFrame f (repairedReference C U a g) (x,i))≤R:=hf _ h4
  rw [←gaugeFramePlaquetteChord f]
  unfold plaquetteGroup
  let A:=gaugeFrame f (repairedReference C U a g) (x,j)
  let B:=gaugeFrame f (repairedReference C U a g) (advance x j,i)
  let D:=gaugeFrame f (repairedReference C U a g) (advance x i,j)
  let E:=gaugeFrame f (repairedReference C U a g) (x,i)
  change chord (A*B*D⁻¹*E⁻¹)≤4*R
  have hAB:=nativeChordMul A B
  have hABD:=nativeChordMul (A*B) D⁻¹
  have hABDE:=nativeChordMul (A*B*D⁻¹) E⁻¹
  rw [chordInv] at hABD hABDE
  change chord A≤R at h1'
  change chord B≤R at h2'
  change chord D≤R at h3'
  change chord E≤R at h4'
  linarith

end
end XuGap.ActualRepairReferenceCell851
#print axioms XuGap.ActualRepairReferenceCell851.passOwner
#print axioms XuGap.ActualRepairReferenceCell851.passingCellRaw
#print axioms XuGap.ActualRepairReferenceCell851.repairedWholeCellFit
#print axioms XuGap.ActualRepairReferenceCell851.repairedReferencePlaquette

namespace XuGap.ActualRepairReferenceSchedule851
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
 ActualRepairReferenceCell851
noncomputable section
variable {n:ℕ}[NeZero n] {Cell:Type}
variable (C:CellComplex (n:=n) (Cell:=Cell))
theorem firstFitGood (V:Config n)(c:Cell)(R:ℝ)(l:List (Site n→SU2))
    (h:∃f∈l,boundaryFit C V c f R):boundaryFit C V c (firstFit C V c R l) R:=by
  classical
  induction l with
  | nil=>simp at h
  | cons f l ih=>
    by_cases hf:boundaryFit C V c f R
    · simp [firstFit,hf]
    · have ht:∃g∈l,boundaryFit C V c g R:=by
        obtain ⟨g,hg,hgfit⟩:=h
        rcases List.mem_cons.mp hg with rfl|hm
        · exact (hf hgfit).elim
        · exact ⟨g,hm,hgfit⟩
      simpa [firstFit,hf] using ih ht

theorem lowerLinkUnchanged (U:Config n)(a:ℝ)(R:ℕ→ℝ)(rank:Cell→ℕ)(net:Cell→List (Site n→SU2))
    (k:ℕ)(g:Frames n Cell)(e:Link n)(he:rank (C.owns e)<k):
    repairedReference C U a (updateRank C U a R rank net k g) e=
      repairedReference C U a g e:=by
  classical
  unfold repairedReference updateRank
  have hh:rank (C.owns e)≠k:=by omega
  simp [hh]

theorem scheduleFitThrough (U:Config n)(a:ℝ)(R:ℕ→ℝ)(ha:∀k,a≤R k)(hR:∀k,0≤R k)
    (rank:Cell→ℕ)(net:Cell→List (Site n→SU2))
    (hRank:∀ c e,e∈C.closure c → C.owns e≠c → rank (C.owns e)<rank c)
    (hGeom:∀ g:Frames n Cell,∀c,¬passes C U c a→
      (∀c',rank c'<rank c → passes C (repairedReference C U a g) c' (R (rank c')))→
      ∃f∈net c,boundaryFit C (repairedReference C U a g) c f (R (rank c)))
    (k:ℕ):
    ∀c,rank c<k → passes C (repairedReference C U a (scheduleFrames C U a R rank net k)) c (R (rank c)):=by
  classical
  induction k with
  | zero=>intro c hc; omega
  | succ k ih=>
    intro c hc
    let g:=scheduleFrames C U a R rank net k
    let g':=updateRank C U a R rank net k g
    change passes C (repairedReference C U a g') c (R (rank c))
    by_cases hlt:rank c<k
    · obtain ⟨f,hf⟩:=ih c hlt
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
      · have hcan:=hGeom g c hpass (fun c' hc'=>ih c' (by omega))
        have hfit:=firstFitGood C (repairedReference C U a g) c (R (rank c)) (net c) hcan
        have hg:g' c=firstFit C (repairedReference C U a g) c (R (rank c)) (net c):=by
          simp [g',updateRank,hr]
        refine ⟨g' c,?_⟩
        intro e he
        by_cases h:C.owns e=c
        · exact failedAssignedFit C U a (R (rank c)) g' c (hR _) hpass e h
        · have hl:rank (C.owns e)<k:=by have hh:=hRank c e he h; omega
          rw [lowerLinkUnchanged C U a R rank net k g e hl,hg]
          exact hfit e he h

end
end XuGap.ActualRepairReferenceSchedule851
#print axioms XuGap.ActualRepairReferenceSchedule851.firstFitGood
#print axioms XuGap.ActualRepairReferenceSchedule851.lowerLinkUnchanged
#print axioms XuGap.ActualRepairReferenceSchedule851.scheduleFitThrough

namespace XuGap.ActualRepairReferenceGenerated851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
 ActualNativeCurvatureChord851 ActualNativeQuaternionChord851
 ActualRepairPathCompatibility851 ActualRepairedGaugeFrame851
 ActualRepairReferenceCell851 ActualRepairReferenceSchedule851
 ActualRepairCompatiblePair851
noncomputable section
variable {n:ℕ}[NeZero n] {Cell:Type}

theorem actualCellFitPlaquette (C:CellComplex (n:=n) (Cell:=Cell))
    (V:Config n)(R:ℝ)(hR:0≤R)(x:Site n)(j i:Fin 4)
    (h:passes C V (C.faceCell x j i) R):
    chord (plaquetteGroup V x j i)≤4*R:=by
  by_cases hji:j=i
  · subst i
    have hP:plaquetteGroup V x j j=1:=by
      unfold plaquetteGroup
      group
    rw [hP]
    have hOne:chord (1:SU2)=0:=by
      unfold chord traceReal
      rw [show fundamental (1:SU2)=(1:Mat2) from rfl]
      norm_num [Matrix.trace,Fin.sum_univ_two]
    rw [hOne]
    linarith
  obtain ⟨f,hf⟩:=h
  rcases C.faceWhole x j i hji with ⟨h1,h2,h3,h4⟩
  have h1':chord (gaugeFrame f V (x,j))≤R:=hf _ h1
  have h2':chord (gaugeFrame f V (advance x j,i))≤R:=hf _ h2
  have h3':chord (gaugeFrame f V (advance x i,j))≤R:=hf _ h3
  have h4':chord (gaugeFrame f V (x,i))≤R:=hf _ h4
  rw [←gaugeFramePlaquetteChord f]
  unfold plaquetteGroup
  let A:=gaugeFrame f V (x,j)
  let B:=gaugeFrame f V (advance x j,i)
  let D:=gaugeFrame f V (advance x i,j)
  let E:=gaugeFrame f V (x,i)
  change chord (A*B*D⁻¹*E⁻¹)≤4*R
  have hAB:=nativeChordMul A B
  have hABD:=nativeChordMul (A*B) D⁻¹
  have hABDE:=nativeChordMul (A*B*D⁻¹) E⁻¹
  rw [chordInv] at hABD hABDE
  change chord A≤R at h1'
  change chord B≤R at h2'
  change chord D≤R at h3'
  change chord E≤R at h4'
  linarith

variable (C:CellComplex (n:=n) (Cell:=Cell))

theorem generatedReferenceCap (U:Config n)(a:ℝ)(R:ℕ→ℝ)(ha:∀k,a≤R k)(hR:∀k,0≤R k)
    (rank:Cell→ℕ)(net:Cell→List (Site n→SU2))
    (hRank:∀ c e,e∈C.closure c → C.owns e≠c → rank (C.owns e)<rank c)
    (hGeom:∀ g:Frames n Cell,∀c,¬passes C U c a→
      (∀c',rank c'<rank c → passes C (repairedReference C U a g) c' (R (rank c')))→
      ∃f∈net c,boundaryFit C (repairedReference C U a g) c f (R (rank c)))
    (K:ℕ)(hK:∀c,rank c<K)(η:ℝ)(hη:∀k<K,4*R k≤η)(x:Site n)(j i:Fin 4):
    chord (plaquetteGroup (generatedReference C U a R rank net K) x j i)≤η:=by
  let c:=C.faceCell x j i
  have hc:=hK c
  have hfit:=scheduleFitThrough C U a R ha hR rank net hRank hGeom K c hc
  have hp:=actualCellFitPlaquette C (generatedReference C U a R rank net K) (R (rank c)) (hR (rank c)) x j i hfit
  exact hp.trans (hη _ hc)

theorem generatedReferencePassingRaw (U:Config n)(a:ℝ)(R:ℕ→ℝ)(rank:Cell→ℕ)
    (net:Cell→List (Site n→SU2))(K:ℕ)(c:Cell)(h:passes C U c a)
    (e:Link n)(he:e∈C.closure c):generatedReference C U a R rank net K e=U e:=by
  exact passingCellRaw C U a _ c h e he

end
end XuGap.ActualRepairReferenceGenerated851
#print axioms XuGap.ActualRepairReferenceGenerated851.actualCellFitPlaquette
#print axioms XuGap.ActualRepairReferenceGenerated851.generatedReferenceCap
#print axioms XuGap.ActualRepairReferenceGenerated851.generatedReferencePassingRaw

namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
 XuGap.ActualRepairReferenceSchedule851 XuGap.ActualRepairReferenceGenerated851
 XuGap.ActualRepairedGaugeFrame851 XuGap.ActualNativeCurvatureChord851
 XuGap.ActualU1GaugeAdmissionU01
noncomputable section
set_option maxHeartbeats 1300000
variable {n m:ℕ}[NeZero n][NeZero m]{FineCell CoarseCell:Type}
namespace ActualOldNativeAlignedScheduledRepair432
variable (R:ActualOldNativeAlignedScheduledRepair432 n m FineCell CoarseCell)
theorem actualCoarseScheduledReferenceCap432(U:Config n)(η:ℝ)
 (ha:∀k,R.aC≤R.RC k)(hR:∀k,0≤R.RC k)
 (hRank:∀c e,e∈R.CC.closure c→R.CC.owns e≠c→R.rankC (R.CC.owns e)<R.rankC c)
 (hGeom:∀g:Frames m CoarseCell,∀c,¬passes R.CC (gaugeFrame (fun x=>(R.gc x)⁻¹) R.V) c R.aC→
    (∀c',R.rankC c'<R.rankC c→passes R.CC
       (repairedReference R.CC (gaugeFrame (fun x=>(R.gc x)⁻¹) R.V) R.aC g) c' (R.RC (R.rankC c')))→
    ∃f∈R.netC c,boundaryFit R.CC
       (repairedReference R.CC (gaugeFrame (fun x=>(R.gc x)⁻¹) R.V) R.aC g) c f (R.RC (R.rankC c)))
 (hK:∀c,R.rankC c<R.KC)(hη:∀k<R.KC,4*R.RC k≤η)(x:Site m)(j i:Fin 4):
 chord (plaquetteGroup (R.pair U).Ustar x j i)≤η:=by
 let V0:=gaugeFrame (fun x=>(R.gc x)⁻¹) R.V
 change chord (plaquetteGroup (gaugeFrame R.gc
    (generatedReference R.CC V0 R.aC R.RC R.rankC R.netC R.KC)) x j i)≤η
 rw [gaugeFramePlaquetteChord]
 exact generatedReferenceCap R.CC V0 R.aC R.RC ha hR R.rankC R.netC hRank hGeom R.KC hK η hη x j i
end ActualOldNativeAlignedScheduledRepair432
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualOldNativeAlignedScheduledRepair432.actualCoarseScheduledReferenceCap432
