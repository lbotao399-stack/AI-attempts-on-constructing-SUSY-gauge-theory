import OriginalActualRepairReferenceCell851
import Mathlib.Tactic

/-! Original deterministic increasing-dimensional finite cell passes.
The candidate frame list is the genuine transformed finite sup-net.
The geometric boundary extension supplies existence in that list
AFTER all lower-rank cells fit. No final repaired cap or independently
chosen per-cell boundary inequality is supplied. -/
namespace XuGap.ActualRepairReferenceSchedule851
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
 ActualRepairReferenceCell851
noncomputable section
variable {n:ℕ}[NeZero n] {Cell:Type}
variable (C:CellComplex (n:=n) (Cell:=Cell))
abbrev Frames (n:ℕ)(Cell:Type):=Cell→Site n→SU2

def boundaryFit (V:Config n)(c:Cell)(g:Site n→SU2)(R:ℝ):Prop:=
  ∀e∈C.closure c,C.owns e≠c→chord (g e.1*V e*(g (advance e.1 e.2))⁻¹)≤R

def firstFit (V:Config n)(c:Cell)(R:ℝ):List (Site n→SU2)→Site n→SU2
  | []=>fun _=>1
  | f::l=>@ite (Site n→SU2) (boundaryFit C V c f R) (Classical.propDecidable _) f (firstFit V c R l)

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

def updateRank (U:Config n)(a:ℝ)(R:ℕ→ℝ)(rank:Cell→ℕ)(net:Cell→List (Site n→SU2))
    (k:ℕ)(g:Frames n Cell):Frames n Cell:=
  fun c=>if rank c=k then firstFit C (repairedReference C U a g) c (R k) (net c) else g c

theorem lowerLinkUnchanged (U:Config n)(a:ℝ)(R:ℕ→ℝ)(rank:Cell→ℕ)(net:Cell→List (Site n→SU2))
    (k:ℕ)(g:Frames n Cell)(e:Link n)(he:rank (C.owns e)<k):
    repairedReference C U a (updateRank C U a R rank net k g) e=
      repairedReference C U a g e:=by
  classical
  unfold repairedReference updateRank
  have hh:rank (C.owns e)≠k:=by omega
  simp [hh]

def scheduleFrames (U:Config n)(a:ℝ)(R:ℕ→ℝ)(rank:Cell→ℕ)(net:Cell→List (Site n→SU2)):
    ℕ→Frames n Cell
  | 0=>fun _ _=>1
  | k+1=>updateRank C U a R rank net k (scheduleFrames U a R rank net k)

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
