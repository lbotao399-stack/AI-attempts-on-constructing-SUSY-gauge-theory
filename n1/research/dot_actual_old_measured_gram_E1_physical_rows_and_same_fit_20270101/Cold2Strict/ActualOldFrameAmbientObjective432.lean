import ActualOldFrameAmbientPath432

/-! Exact literal complete pair objective under true forward/reverse
ambient extension. Smooth jointly in actual physical matrix data,
log frame and input. Physical reentry fixes both directions to
same SU2 configuration, not a new physical branch. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]{I:Type}[Fintype I]
local notation "E"=>ActualOldFrameAmbient432 n×(ActualFrameInput n×FrameVec I)
variable {J:Type}[Fintype J]

def actualOldAmbientPairMatrix432(F:ActualOldFrameAmbient432 n)(W:ActualFramePairRoutes n I J)
    (a:ActualFrameInput n)(x u:I)(o:J):Mat2:=
  actualOldAmbientPathMatrix432 F a W.root (W.preliminary x)*
    actualOldAmbientPathMatrix432 F a (W.site x) (W.pair x u o)*
    actualOldAmbientPathMatrix432 F a (endSigned W.root (W.preliminary u))
      (reverseGaugeRoute (W.preliminary u))

def actualOldAmbientObjective432(F:ActualOldFrameAmbient432 n)(W:ActualFramePairRoutes n I J)
    (a:ActualFrameInput n)(z:FrameVec I):ℝ:=
  ((Fintype.card I:ℝ)^2)⁻¹*
    ∑x:I,∑u:I,∑o:J,W.weight o*
      (1-(1/2:ℝ)*traceReal
        (actualFrameExp (fun c=>z (x,c))*actualOldAmbientPairMatrix432 F W a x u o*
         actualFrameExp (fun c=>-z (u,c))))

theorem actualOldAmbientPairPhysical432(U:Config n)(W:ActualFramePairRoutes n I J)
    (a:ActualFrameInput n)(x u:I)(o:J):
    actualOldAmbientPairMatrix432 (actualOldFrameAmbientPhysical432 U) W a x u o=
      actualFramePairMatrix U W a x u o:=by
  simp [actualOldAmbientPairMatrix432,actualFramePairMatrix,actualOldAmbientPathPhysical432]

theorem actualOldAmbientObjectivePhysical432(U:Config n)(W:ActualFramePairRoutes n I J)
    (a:ActualFrameInput n)(z:FrameVec I):
    actualOldAmbientObjective432 (actualOldFrameAmbientPhysical432 U) W a z=
      actualFrameObjective U W a z:=by
  simp [actualOldAmbientObjective432,actualFrameObjective,actualOldAmbientPairPhysical432]

open XuGap.ActualPhysicalFlatSymbolEntry851

theorem actualOldAmbientPairEntrySmooth432(W:ActualFramePairRoutes n I J)
    (x u:I)(o:J)(i j:Fin 2):
    ContDiff ℝ ⊤ (fun az:E=>actualOldAmbientPairMatrix432 az.1 W az.2.1 x u o i j):=by
  unfold actualOldAmbientPairMatrix432
  apply actualOldMatrixEntryProductSmooth432
  · intro i j
    apply actualOldMatrixEntryProductSmooth432
    · intro i j
      exact actualOldAmbientPathEntrySmooth432 W.root (W.preliminary x) i j
    · intro i j
      exact actualOldAmbientPathEntrySmooth432 (W.site x) (W.pair x u o) i j
  · intro i j
    exact actualOldAmbientPathEntrySmooth432 (endSigned W.root (W.preliminary u)) (reverseGaugeRoute (W.preliminary u)) i j

theorem actualOldAmbientResidualEntrySmooth432(W:ActualFramePairRoutes n I J)
    (x u:I)(o:J)(i j:Fin 2):
    ContDiff ℝ ⊤ (fun az:E=>(actualFrameExp (fun c=>az.2.2 (x,c))*
      actualOldAmbientPairMatrix432 az.1 W az.2.1 x u o*actualFrameExp (fun c=>-az.2.2 (u,c))) i j):=by
  apply actualOldMatrixEntryProductSmooth432
  · intro i j
    apply actualOldMatrixEntryProductSmooth432
    · intro i j
      have h:ContDiff ℝ ⊤ (fun p:E=>fun c:Fin 3=>p.2.2 (x,c)):=by fun_prop
      exact (actualFrameExpEntrySmooth432 i j).comp h
    · intro i j
      exact actualOldAmbientPairEntrySmooth432 W x u o i j
  · intro i j
    have h:ContDiff ℝ ⊤ (fun p:E=>fun c:Fin 3=>-p.2.2 (u,c)):=by fun_prop
    exact (actualFrameExpEntrySmooth432 i j).comp h

theorem actualOldAmbientObjectiveSmooth432(W:ActualFramePairRoutes n I J):
    ContDiff ℝ ⊤ (fun az:E=>actualOldAmbientObjective432 az.1 W az.2.1 az.2.2):=by
  unfold actualOldAmbientObjective432
  apply ContDiff.mul contDiff_const
  apply ContDiff.sum
  intro x _
  apply ContDiff.sum
  intro u _
  apply ContDiff.sum
  intro o _
  apply ContDiff.mul contDiff_const
  apply ContDiff.sub contDiff_const
  apply ContDiff.mul contDiff_const
  unfold traceReal Matrix.trace
  have hh:ContDiff ℝ ⊤ (fun az:E=>∑i:Fin 2,
      (actualFrameExp (fun c=>az.2.2 (x,c))*actualOldAmbientPairMatrix432 az.1 W az.2.1 x u o*
        actualFrameExp (fun c=>-az.2.2 (u,c))) i i):=by
    apply ContDiff.sum
    intro i _
    exact actualOldAmbientResidualEntrySmooth432 W x u o i i
  exact Complex.reCLM.contDiff.comp hh

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldAmbientObjectivePhysical432
#print axioms Step17Source.Occupied.HardTwo.actualOldAmbientObjectiveSmooth432
