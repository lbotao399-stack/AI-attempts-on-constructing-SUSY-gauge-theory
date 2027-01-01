import ActualOrdinaryBareCorrectedTUniformAnalytic432

/-! Literal corrected ordinary bare history Fstar and B=double
Bianchi lift, with actual uniform before-L common analytic width.
No assumed analytic defect, closure, or independent B source. 
The positive three-form root and symmetry are separate. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
open Set

def actualBareCorrectedDefectWidth432 (J:ℕ)(κmin:ℝ)(row:ActualOrdinaryRowConstants):ℝ:=
  min (actualBareUniformModifiedWidth432 J κmin row.σfine)
      (actualBareUniformModifiedWidth432 J κmin row.σout)

theorem actualOrdinaryBareCorrectedFstarUniformAnalytic432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(hA:ActualHistUniformAdmission432 J steps)
    (hAo:ActualHistUniformAdmission432 J (steps++[step]))
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)
    (hκ:∀s∈steps++[step],κmin≤s.κ)(hσf:0≤row.σfine)(hσo:0≤row.σout):
    let w:=actualBareCorrectedDefectWidth432 J κmin row
    0<w ∧ w<Real.pi ∧
    ∀p∈actualHistoryComplexBox432 w,AnalyticAt ℂ
      (actualOrdinaryFstar (actualOrdinaryBareDiagonalHistory432 steps) step row) p:=by
  let S:=actualOrdinaryBareDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  let w:=actualBareCorrectedDefectWidth432 J κmin row
  have hO:actualOrdinaryBareDiagonalHistory432 (steps++[step])=O:=by
    unfold O S actualOrdinaryBareDiagonalHistory432
    rw [List.foldl_append]
    rfl
  have hκi:∀s∈steps,κmin≤s.κ:=fun s hs=>hκ s (List.mem_append_left _ hs)
  have hodd:step.L%2=1:=
    (actualHistAdmissionWidths432 J _ hAo step (by simp)).1
  obtain ⟨hf,hfW,hfD⟩:=actualOrdinaryBareUniformModifiedDetNonzero432 J steps hA hJ κmin hmin hκi row.σfine hσf
  obtain ⟨ho,hoW,hoD⟩:=actualOrdinaryBareUniformModifiedDetNonzero432 J _ hAo hJ κmin hmin hκ row.σout hσo
  have hW:=actualOrdinaryBareUniformMetricAnalytic432 J steps hA hJ κmin hmin hκi
  have hWO:=actualOrdinaryBareUniformMetricAnalytic432 J _ hAo hJ κmin hmin hκ
  have hw:0<w:=lt_min hf ho
  have hwf:w≤actualBareUniformModifiedWidth432 J κmin row.σfine:=min_le_left _ _
  have hwo:w≤actualBareUniformModifiedWidth432 J κmin row.σout:=min_le_right _ _
  have hwH:w≤actualBareUniformHWidth432 J κmin:=by linarith
  refine ⟨hw,lt_of_le_of_lt hwH hW.2.1,?_⟩
  intro p hp
  have hT:=actualOrdinaryBareCorrectedTUniformAnalytic432 J steps step hA hAo hJ κmin hmin hκ w hw hwH
  have hK (q:HistMomentum)(hq:q∈actualHistoryComplexBox432 w):
      AnalyticAt ℂ (actualModifiedHinv S row.σfine) q:=
    actualModifiedHistoryHinvAnalyticAt432 S row.σfine q
      (hW.2.2.1 q (actualHistPhysicalBoxMono432 hwH hq))
      (actualOrdinaryBareUniformRegularDetNonzero432 J steps hA hJ κmin hmin hκi q
        (actualHistPhysicalBoxMono432 hwH hq))
  have hKo:AnalyticAt ℂ (actualModifiedHinv O row.σout) p:=by
    rw [←hO]
    exact actualModifiedHistoryHinvAnalyticAt432 _ row.σout p
      (hWO.2.2.1 p (actualHistPhysicalBoxMono432 hwH hp))
      (actualOrdinaryBareUniformRegularDetNonzero432 J _ hAo hJ κmin hmin hκ p
        (actualHistPhysicalBoxMono432 hwH hp))
  have hHo:AnalyticAt ℂ (actualModifiedH O row.σout) p:=by
    rw [←hO]
    exact (actualOrdinaryBareUniformModifiedMetric432 J _ hAo hJ κmin hmin hκ row.σout hσo).2 p
      (actualHistPhysicalBoxMono432 hwo hp) |>.1
  exact actualOrdinaryFstarAnalyticAt432 S step row p (hT p hp)
    (hT (-p) (actualHistPhysicalBoxNeg432 w p hp))
    (fun l=>hK _ (actualHistAliasPhysicalBox432 step.L hodd w hw p hp l))
    hKo hHo

theorem actualOrdinaryBareCorrectedDoubleBianchi432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(hA:ActualHistUniformAdmission432 J steps)
    (hAo:ActualHistUniformAdmission432 J (steps++[step]))
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)
    (hκ:∀s∈steps++[step],κmin≤s.κ)(hσf:0≤row.σfine)(hσo:0≤row.σout):
    let F:=actualOrdinaryFstar (actualOrdinaryBareDiagonalHistory432 steps) step row
    let w:=actualBareCorrectedDefectWidth432 J κmin row
    0<w ∧
    (∀I K,AnalyticOnNhd ℂ (fun p=>histDoubleBianchiLift F p I K)
      (actualHistoryComplexBox432 w)) ∧
    ∀p∈actualHistoryComplexBox432 w,
      histDnextStar 2 p*histDoubleBianchiLift F p*histDnext 2 p=F p:=by
  let S:=actualOrdinaryBareDiagonalHistory432 steps
  let F:=actualOrdinaryFstar S step row
  let w:=actualBareCorrectedDefectWidth432 J κmin row
  let a:Fin 4→ℝ:=fun _=>-(Real.pi+w)
  let b:Fin 4→ℝ:=fun _=>Real.pi+w
  obtain ⟨hw,hw',hF⟩:=actualOrdinaryBareCorrectedFstarUniformAnalytic432 J steps step row hA hAo hJ κmin hmin hκ hσf hσo
  have hBox:actualHistoryComplexBox432 w=actualHistoryOpenRectBox432 a b w:=by
    ext p
    simp only [actualHistoryComplexBox432,actualHistoryOpenRectBox432,
      actualHistoryComplexRectangle432,Set.mem_setOf_eq,a,b,abs_lt]
    exact ⟨fun h i=>⟨(h i).1.1,(h i).1.2,(h i).2.1,(h i).2.2⟩,
      fun h i=>⟨⟨(h i).1,(h i).2.1⟩,⟨(h i).2.2.1,(h i).2.2.2⟩⟩⟩
  have hIn:=actualHistAdmissionWidths432 J steps hA
  have hStep:=actualHistAdmissionWidths432 J (steps++[step]) hAo step (by simp)
  have hC:∀p∈actualHistoryOpenRectBox432 a b w,(∀i,(p i).im=0)→
      F p*histD1 p=0 ∧ histD1star p*F p=0:=by
    intro p hp hpR
    rw [←hBox] at hp
    exact actualOrdinaryBareCorrectedDefectClosure432 steps step row
      (fun s hs=>by have h:= (hIn s hs).2.1; omega)
      (fun s hs=>hmin.trans_le (hκ s (List.mem_append_left _ hs)))
      (fun s hs=>(hIn s hs).1)
      (by omega) (hmin.trans_le (hκ step (by simp))) hStep.1
      (by omega) hσf hσo p (fun i=>⟨hpR i,(hp i).1.trans (by linarith)⟩)
  have hCpl:=actualOrdinaryFstarComplexBianchi432 S step row a b w (by
      intro i; simp [a,b]; linarith [Real.pi_pos]) hw
    (fun p hp=>hF p (hBox.symm ▸ hp)) hC
  refine ⟨hw, actualHistDoubleBianchiMatrix432 (actualHistoryComplexBox432 w)
    (actualHistoryExteriorPhysicalBoxDomain432 w hw hw') F
    (fun I K p hp=>(analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp (hF p hp)) I)) K)
    (fun p hp=>(hCpl p (hBox ▸ hp)).2)
    (fun p hp=>(hCpl p (hBox ▸ hp)).1)⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryBareCorrectedDoubleBianchi432
