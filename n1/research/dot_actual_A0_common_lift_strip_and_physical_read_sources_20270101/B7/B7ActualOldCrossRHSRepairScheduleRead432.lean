import OriginalActualRepairScheduleLocalReads851
import ActualOldRHSRepairReferenceBorel432

/-! Original RHS deterministic repair across two different global
ξ instruction completions. Only the related physical owner cells
and their full lower closure matter. Actual ordered candidate nets
agree on their own relevant vertices, not globally; a zero or
failed boundary test is retained. Different remote cell types,
partitions, or global frame functions are allowed. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
  XuGap.ActualRepairReferenceSchedule851 XuGap.ActualRepairReferenceGenerated851
  XuGap.ActualRepairedGaugeFrame851
noncomputable section
variable {n:ℕ}[NeZero n]{C D:Type}
variable (CC:CellComplex (n:=n)(Cell:=C))(DD:CellComplex (n:=n)(Cell:=D))
variable (U V:Config n)(a:ℝ)(R:ℕ→ℝ)
variable (rankC:C→ℕ)(rankD:D→ℕ)
variable (netC:C→List (Site n→SU2))(netD:D→List (Site n→SU2))

def actualOldCellClosureVertices432(c:C):Finset (Site n):=
  (CC.closure c).image Prod.fst ∪
    (CC.closure c).image (fun e=>advance e.1 e.2)

def actualOldCellFrameAgreement432(c:C)(f g:Site n→SU2):Prop:=
  ∀x∈actualOldCellClosureVertices432 CC c,f x=g x

/-- The actual direct ξ local geometry decoder supplies this
relation via the common genuine cells on the complete owner
closure: same closure, same boundary/owners, rank, and same
ordered transported candidate values at the actual vertices.
No equality of global instruction or cell type. -/
structure ActualOldCrossRepairGeometry432 (rel:C→D→Prop) where
  closure:∀c d,rel c d→CC.closure c=DD.closure d
  rank:∀c d,rel c d→rankC c=rankD d
  boundary:∀c d,rel c d→∀e∈CC.closure c,CC.owns e=c↔DD.owns e=d
  owners:∀c d,rel c d→∀e∈CC.closure c,rel (CC.owns e) (DD.owns e)
  candidates:∀c d,rel c d→List.Forall₂ (actualOldCellFrameAgreement432 CC c) (netC c) (netD d)
  raw:∀c d,rel c d→∀e∈CC.closure c,U e=V e

variable {rel:C→D→Prop}
variable (G:ActualOldCrossRepairGeometry432 CC DD U V rankC rankD netC netD rel)

theorem actualOldCrossRepairPassEq432(c:C)(d:D)(h:rel c d):
    passes CC U c a↔passes DD V d a:=by
  unfold passes fit
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨g,fun e he=>by
      have he':e∈CC.closure c:=(G.closure c d h).symm ▸ he
      rw [←G.raw c d h e he'];exact hg e he'⟩
  · rintro ⟨g,hg⟩
    exact ⟨g,fun e he=>by
      rw [G.raw c d h e he];exact hg e (G.closure c d h ▸ he)⟩

theorem actualOldCrossRepairReferenceAt432(e:Link n)
    (h:rel (CC.owns e) (DD.owns e))
    (f:C→Site n→SU2)(g:D→Site n→SU2)
    (hf:actualOldCellFrameAgreement432 CC (CC.owns e) (f (CC.owns e)) (g (DD.owns e))):
    repairedReference CC U a f e=repairedReference DD V a g e:=by
  classical
  have hp:=actualOldCrossRepairPassEq432 CC DD U V a rankC rankD netC netD G _ _ h
  unfold repairedReference
  by_cases he:passes CC U (CC.owns e) a
  · rw [if_pos he,if_pos (hp.mp he)]
    exact G.raw _ _ h e (CC.ownedMem e)
  · rw [if_neg he,if_neg (fun hp'=>he (hp.mpr hp'))]
    rw [hf e.1 (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e,CC.ownedMem e,rfl⟩)),
      hf (advance e.1 e.2) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,CC.ownedMem e,rfl⟩))]

theorem actualOldCrossRepairBoundaryEq432(c:C)(d:D)(h:rel c d)
    (W W':Config n)(hW:∀e∈CC.closure c,W e=W' e)(f g:Site n→SU2)
    (hf:actualOldCellFrameAgreement432 CC c f g)(b:ℝ):
    boundaryFit CC W c f b↔boundaryFit DD W' d g b:=by
  have he1:∀e∈CC.closure c,f e.1=g e.1:=fun e he=>
    hf _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e,he,rfl⟩))
  have he2:∀e∈CC.closure c,f (advance e.1 e.2)=g (advance e.1 e.2):=fun e he=>
    hf _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,he,rfl⟩))
  constructor
  · intro hx e he hb
    have he':e∈CC.closure c:=(G.closure c d h).symm ▸ he
    rw [←hW e he',←he1 e he',←he2 e he']
    exact hx e he' (fun hh=>hb ((G.boundary c d h e he').mp hh))
  · intro hx e he hb
    rw [hW e he,he1 e he,he2 e he]
    exact hx e (G.closure c d h ▸ he) (fun hh=>hb ((G.boundary c d h e he).mpr hh))

theorem actualOldCrossFirstFitEq432(c:C)(d:D)(h:rel c d)
    (W W':Config n)(hW:∀e∈CC.closure c,W e=W' e)(b:ℝ)
    (fs gs:List (Site n→SU2))
    (hn:List.Forall₂ (actualOldCellFrameAgreement432 CC c) fs gs):
    actualOldCellFrameAgreement432 CC c (firstFit CC W c b fs) (firstFit DD W' d b gs):=by
  classical
  induction hn with
  | nil=>intro x hx;rfl
  | @cons f g fs gs hfg hn ih=>
    have hfit:=actualOldCrossRepairBoundaryEq432 CC DD U V rankC rankD netC netD G
      c d h W W' hW f g hfg b
    by_cases hf:boundaryFit CC W c f b
    · simpa [firstFit,hf,hfit.mp hf] using hfg
    · simpa [firstFit,hf,show ¬boundaryFit DD W' d g b from fun hp=>hf (hfit.mpr hp)] using ih

/-- Simultaneous actual finite original rank schedule induction.
Only lower/current owner closures of the related cells and
their complete tests occur. Candidate lists need not agree at
unqueried far sites. -/
theorem actualOldCrossScheduleFramesEq432(k:ℕ):
    ∀c d,rel c d→actualOldCellFrameAgreement432 CC c
      (scheduleFrames CC U a R rankC netC k c)
      (scheduleFrames DD V a R rankD netD k d):=by
  classical
  induction k with
  | zero=>intro c d h x hx;rfl
  | succ k ih=>
    intro c d h
    simp only [scheduleFrames,updateRank]
    by_cases hr:rankC c=k
    · have hr':rankD d=k:=(G.rank c d h).symm.trans hr
      rw [if_pos hr,if_pos hr']
      apply actualOldCrossFirstFitEq432 CC DD U V rankC rankD netC netD G c d h _ _ _ _ _ _
      · intro e he
        have howner:=G.owners c d h e he
        exact actualOldCrossRepairReferenceAt432 CC DD U V a rankC rankD netC netD G e howner
          _ _ (ih _ _ howner)
      · exact G.candidates c d h
    · have hr':rankD d≠k:=fun h'=>hr ((G.rank c d h).trans h')
      rw [if_neg hr,if_neg hr']
      exact ih c d h

theorem actualOldCrossGeneratedReferenceEq432(k:ℕ)(e:Link n)
    (h:rel (CC.owns e) (DD.owns e)):
    generatedReference CC U a R rankC netC k e=
      generatedReference DD V a R rankD netD k e:=by
  unfold generatedReference
  exact actualOldCrossRepairReferenceAt432 CC DD U V a rankC rankD netC netD G e h
    _ _ (actualOldCrossScheduleFramesEq432 CC DD U V a R rankC rankD netC netD G k _ _ h)

end
end Step17Source.Occupied.Marked
