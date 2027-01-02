import OriginalActualRepairReferenceGenerated851

/-! Literal fixed-instruction actual repair locality. The complete
owner closure contains every lower cell closure by CellComplex.lowerClosure.
All candidate tests (including failed ones) and assigned frame values
are read only there. This is conditional on the same actual C/rank/net,
not independence of overlapping instruction records. -/
namespace XuGap.ActualRepairScheduleLocalReads851
open ActualFiniteSU2OverlapU01 ActualRepairReferenceCell851
 ActualRepairReferenceSchedule851 ActualRepairReferenceGenerated851
noncomputable section
variable {n:ℕ}[NeZero n] {Cell:Type}
variable (C:CellComplex (n:=n) (Cell:=Cell))

def ClosureAgree (U V:Config n)(c:Cell):Prop:=
  ∀e∈C.closure c,U e=V e

theorem passesLocal (U V:Config n)(c:Cell)(a:ℝ)
    (h:ClosureAgree C U V c):passes C U c a ↔ passes C V c a:=by
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨g,?_⟩
    intro e he
    rw [←h e he]
    exact hg e he
  · rintro ⟨g,hg⟩
    refine ⟨g,?_⟩
    intro e he
    rw [h e he]
    exact hg e he

theorem boundaryFitLocal (U V:Config n)(c:Cell)(R:ℝ)(g:Site n→SU2)
    (h:ClosureAgree C U V c):boundaryFit C U c g R ↔ boundaryFit C V c g R:=by
  constructor
  · intro hu e he hh
    rw [←h e he]
    exact hu e he hh
  · intro hv e he hh
    rw [h e he]
    exact hv e he hh

theorem firstFitLocal (U V:Config n)(c:Cell)(R:ℝ)(l:List (Site n→SU2))
    (h:ClosureAgree C U V c):
    firstFit C U c R l=firstFit C V c R l:=by
  classical
  induction l with
  | nil=>rfl
  | cons f l ih=>
    by_cases hu:boundaryFit C U c f R
    · have hv:boundaryFit C V c f R:=(boundaryFitLocal C U V c R f h).mp hu
      simp [firstFit,hu,hv]
    · have hv:¬boundaryFit C V c f R:=fun hh=>hu ((boundaryFitLocal C U V c R f h).mpr hh)
      simp [firstFit,hu,hv,ih]

theorem repairedReferenceLocalAt (U V:Config n)(a:ℝ)(gU gV:Frames n Cell)
    (e:Link n)(h:ClosureAgree C U V (C.owns e))
    (hg:gU (C.owns e)=gV (C.owns e)):
    repairedReference C U a gU e=repairedReference C V a gV e:=by
  classical
  unfold repairedReference
  by_cases hu:passes C U (C.owns e) a
  · have hv:passes C V (C.owns e) a:=(passesLocal C U V _ a h).mp hu
    simp [hu,hv,h e (C.ownedMem e)]
  · have hv:¬passes C V (C.owns e) a:=fun hh=>hu ((passesLocal C U V _ a h).mpr hh)
    simp [hu,hv,hg]

theorem scheduleFramesLocal (U V:Config n)(a:ℝ)(R:ℕ→ℝ)(rank:Cell→ℕ)
    (net:Cell→List (Site n→SU2))(k:ℕ):
    ∀ c,ClosureAgree C U V c→
      scheduleFrames C U a R rank net k c=scheduleFrames C V a R rank net k c:=by
  classical
  induction k with
  | zero=>intro c h; rfl
  | succ k ih=>
    intro c h
    simp only [scheduleFrames,updateRank]
    by_cases hr:rank c=k
    · rw [if_pos hr,if_pos hr]
      apply firstFitLocal
      intro e he
      have ho:ClosureAgree C U V (C.owns e):=fun l hl=>h l (C.lowerClosure c e he hl)
      exact repairedReferenceLocalAt C U V a _ _ e ho (ih _ ho)
    · rw [if_neg hr,if_neg hr]
      exact ih c h

theorem generatedReferenceLocalAt (U V:Config n)(a:ℝ)(R:ℕ→ℝ)(rank:Cell→ℕ)
    (net:Cell→List (Site n→SU2))(k:ℕ)(e:Link n)
    (h:ClosureAgree C U V (C.owns e)):
    generatedReference C U a R rank net k e=generatedReference C V a R rank net k e:=by
  unfold generatedReference
  exact repairedReferenceLocalAt C U V a _ _ e h (scheduleFramesLocal C U V a R rank net k _ h)

end
end XuGap.ActualRepairScheduleLocalReads851
#print axioms XuGap.ActualRepairScheduleLocalReads851.passesLocal
#print axioms XuGap.ActualRepairScheduleLocalReads851.boundaryFitLocal
#print axioms XuGap.ActualRepairScheduleLocalReads851.firstFitLocal
#print axioms XuGap.ActualRepairScheduleLocalReads851.repairedReferenceLocalAt
#print axioms XuGap.ActualRepairScheduleLocalReads851.scheduleFramesLocal
#print axioms XuGap.ActualRepairScheduleLocalReads851.generatedReferenceLocalAt
