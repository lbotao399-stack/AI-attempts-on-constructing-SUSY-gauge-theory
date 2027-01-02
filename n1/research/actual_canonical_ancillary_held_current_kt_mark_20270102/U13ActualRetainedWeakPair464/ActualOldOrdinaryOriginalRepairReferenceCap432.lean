import ActualOldOrdinaryOriginalRepairReference432
namespace XuGap.ActualRepairReferenceCell851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualRepairPathCompatibility851 ActualRepairedGaugeFrame851 ActualNativeCurvatureChord851 ActualRepairClippedField851 ActualNativeQuaternionChord851
noncomputable section
variable {n:ℕ}[NeZero n]{Cell:Type}
variable (C:CellComplex (n := n) (Cell := Cell))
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
  let c:=C.faceCell x j i
  obtain ⟨f,hf⟩:=repairedWholeCellFit C U a R g ha hR hBoundary c
  rcases C.faceWhole x j i with ⟨h1,h2,h3,h4⟩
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
#print axioms XuGap.ActualRepairReferenceCell851.repairedWholeCellFit
#print axioms XuGap.ActualRepairReferenceCell851.repairedReferencePlaquette

noncomputable section
namespace XuGap.ActualRepairReferenceCell851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualRepairPathCompatibility851 ActualRepairedGaugeFrame851 ActualNativeCurvatureChord851
variable {n:ℕ}[NeZero n]{Cell:Type}
theorem actualOldOrdinaryOriginalRepairReferenceUndoCap432(C:CellComplex (n := n) (Cell := Cell))(U:Config n)(a R:ℝ)
    (g:Cell→Site n→SU2)(frame:Site n→SU2)(ha:a≤R)(hR:0≤R)
    (hBoundary:∀c,¬passes C (gaugeFrame frame U) c a→∀ e∈C.closure c,C.owns e≠c→
      chord (g c e.1*repairedReference C (gaugeFrame frame U) a g e*(g c (advance e.1 e.2))⁻¹)≤R)
    (x:Site n)(i j:Fin 4):
    chord (plaquetteGroup (actualOldOrdinaryOriginalReferenceUndo432 C U a g frame) x i j)≤4*R:=by
  unfold actualOldOrdinaryOriginalReferenceUndo432
  rw [gaugeFramePlaquetteChord]
  exact repairedReferencePlaquette C (gaugeFrame frame U) a R g ha hR hBoundary x i j
end XuGap.ActualRepairReferenceCell851
#print axioms XuGap.ActualRepairReferenceCell851.actualOldOrdinaryOriginalRepairReferenceUndoCap432
