import ActualOldReverseMovingNetRepairMeasurable432

/-! Native same-X actual relative link clipping Borel,
including the true identity default outside chart.
Entry formula is native anglePath quaternion (not a
chosen new extension). Then rebind the same actual
Vstar/Ustar, independent raw/repaired tree paths. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
  ActualNativeCurvatureChord851 ActualRepairCompactAngle851
  ActualRepairReferenceMeasurable851 ActualRepairClippedField851
  ActualRepairCompatiblePair851 ActualRepairedGaugeFrame851
  ActualReplicaParent851 ActualReplicaPlaquette851
  ActualOldReverseRawTaggedPredictor432
open Set MeasureTheory
noncomputable section

theorem actualOldCompactClipMeasurable432(d0:ℝ)(χ:ℝ→ℝ)(hχ:Measurable χ):
    Measurable (fun u:SU2=>compactClip u d0 χ):=by
  classical
  let S:={u:SU2|0<chord u ∧ chord u<2*d0 ∧ d0<1}
  have hS:MeasurableSet S:=by
    exact (measurableSet_lt measurable_const chordContinuous.measurable).inter
      ((measurableSet_lt chordContinuous.measurable measurable_const).inter
        (MeasurableSet.const _))
  have hFund:Continuous fundamental:=by
    unfold fundamental ActualSU2HaarU01.mat
    fun_prop
  have hEntry:∀i j:Fin 2,Measurable (fun u:SU2=>fundamental u i j):=
    fun i j=>(measurable_pi_apply j).comp ((measurable_pi_apply i).comp hFund.measurable)
  have ha:Measurable angle:=Real.continuous_arccos.measurable.comp
    (Complex.continuous_re.measurable.comp (hEntry 0 0))
  let t:=fun u:SU2=>χ (chord u^2/d0^2)
  have ht:Measurable t:=hχ.comp ((chordContinuous.measurable.pow 2).div_const _)
  have hs:Measurable (fun u:SU2=>angleScale u (t u)):=by
    unfold angleScale
    exact (Real.continuous_sin.measurable.comp (ht.mul ha)).div
      (Real.continuous_sin.measurable.comp ha)
  have hA:Measurable (fun u:SU2=>Real.cos(t u*angle u)):=
    Real.continuous_cos.measurable.comp (ht.mul ha)
  have hB:Measurable (fun u:SU2=>angleScale u (t u)*(fundamental u 0 0).im):=
    hs.mul (Complex.continuous_im.measurable.comp (hEntry 0 0))
  have hC:Measurable (fun u:SU2=>angleScale u (t u)*(fundamental u 0 1).re):=
    hs.mul (Complex.continuous_re.measurable.comp (hEntry 0 1))
  have hD:Measurable (fun u:SU2=>angleScale u (t u)*(fundamental u 0 1).im):=
    hs.mul (Complex.continuous_im.measurable.comp (hEntry 0 1))
  let Q:=fun u:SU2=>quat (Real.cos(t u*angle u))
    (angleScale u (t u)*(fundamental u 0 0).im)
    (angleScale u (t u)*(fundamental u 0 1).re)
    (angleScale u (t u)*(fundamental u 0 1).im)
  have hQ:∀i j:Fin 2,Measurable (fun u=>Q u i j):=by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Q,quat,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
        Matrix.empty_val] <;>
      fun_prop
  apply actualNativeSU2FromEntriesMeasurable432
  intro i j
  have he:(fun u:SU2=>fundamental (compactClip u d0 χ) i j)=
    Set.piecewise S (fun u=>Q u i j) (fun _=>fundamental (1:SU2) i j):=by
    funext u
    by_cases h:0<chord u ∧ chord u<2*d0 ∧ d0<1
    · simp only [compactClip,dif_pos h,Set.piecewise,S,h,mem_setOf_eq,if_true]
      unfold anglePath
      rw [unitQuat_fund]
      rfl
    · simp [compactClip,h,Set.piecewise,S]
  rw [he]
  exact (hQ i j).piecewise hS measurable_const

variable {Z:Type*}[MeasurableSpace Z]
variable {n m:ℕ}[NeZero n][NeZero m]

theorem actualOldCenteredReplicaMeasurable432(L:ℕ)(U:Z→Config m)(hU:Measurable U):
    Measurable (fun z=>centeredReplica (n:=n) L (U z)):=by
  classical
  apply measurable_pi_lambda _;intro e
  by_cases h:crosses L e.1 e.2
  · simpa [centeredReplica,h] using (measurable_pi_apply _).comp hU
  · simpa [centeredReplica,h] using (measurable_const (α:=Z) (a:=(1:SU2)))

theorem actualOldClippedFieldMeasurable432(V R:Z→Config n)
    (d0:ℝ)(χ:ℝ→ℝ)(hχ:Measurable χ)(hV:Measurable V)(hR:Measurable R):
    Measurable (fun z=>clippedField (V z) (R z) d0 χ):=by
  apply measurable_pi_lambda _;intro e
  unfold clippedField
  have hv:Measurable (fun z=>V z e):=(measurable_pi_apply e).comp hV
  have hr:Measurable (fun z=>R z e):=(measurable_pi_apply e).comp hR
  exact ((actualOldCompactClipMeasurable432 d0 χ hχ).comp (hv.mul hr.inv)).mul hr

theorem actualOldAuxiliaryUndoFrameMeasurable432
    (U:Z→Config n)(F:ActualAuxiliaryForestPaths n)(hU:Measurable U)(x:Site n):
    Measurable (fun z=>actualAuxiliaryUndoFrame (U z) F x):=
  ((rawSignedTransportContinuous432 (F.root x) (F.route x)).measurable.comp hU).inv

theorem actualOldRepairedFineMeasurable432(L:ℕ)(U:Z→Config m)(V:Z→Config n)
    (F:ActualAuxiliaryForestPaths n)(d0:ℝ)(χ:ℝ→ℝ)
    (hχ:Measurable χ)(hU:Measurable U)(hV:Measurable V):
    Measurable (fun z=>repairedFine L (U z) (V z) (actualAuxiliaryUndoFrame (V z) F) d0 χ):=by
  unfold repairedFine
  let g:=fun z=>actualAuxiliaryUndoFrame (V z) F
  have hg:∀x,Measurable (fun z=>g z x):=actualOldAuxiliaryUndoFrameMeasurable432 V F hV
  exact actualOldGaugeFrameMeasurable432 g _
    hg (actualOldClippedFieldMeasurable432
      (fun z=>gaugeFrame (fun x=>(g z x)⁻¹) (V z))
      (fun z=>centeredReplica L (U z)) d0 χ hχ
      (actualOldGaugeFrameMeasurable432 (fun z x=>(g z x)⁻¹) V
        (fun x=>(hg x).inv) hV)
      (actualOldCenteredReplicaMeasurable432 L U hU))

end
end Step17Source.Occupied.Marked
