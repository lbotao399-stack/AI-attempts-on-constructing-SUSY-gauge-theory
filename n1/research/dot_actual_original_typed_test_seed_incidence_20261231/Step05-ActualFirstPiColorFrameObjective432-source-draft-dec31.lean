import Step05ActualFirstPiColorFrameExp432

/-! Literal finite actual pair objective is invariant under the
same physical global pi-color conjugation, with true ordered
routes and same frozen preliminary/frame labels. Actual mean-zero
stationary root and its uniqueness domain remain source receipts. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]
variable {I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]

def actualFirstPiColorFrameVec432 (a:Fin 3)(z:FrameVec I):FrameVec I:=
  fun p=>actualFirstPiColorSign432 a p.2*z p

theorem actualFirstPiColorPairMatrix432
    (a:Fin 3)(U:Config n)(W:ActualFramePairRoutes n I J)
    (v:ActualFrameInput n)(x y:I)(o:J):
    actualFramePairMatrix (actualFirstPiColorField432 a U) W
      (actualFirstPiColorInput432 a v) x y o=
      fundamental (actualFirstPiColorGroup432 a)*actualFramePairMatrix U W v x y o*
        star (fundamental (actualFirstPiColorGroup432 a)):=by
  let G:=fundamental (actualFirstPiColorGroup432 a)
  have hG:star G*G=1:=fund_unitaryL _
  unfold actualFramePairMatrix
  simp only [actualFirstPiColorFramePath432]
  change (G*actualFramePathMatrix U v W.root (W.preliminary x)*star G)*
    (G*actualFramePathMatrix U v (W.site x) (W.pair x y o)*star G)*
    (G*actualFramePathMatrix U v (endSigned W.root (W.preliminary y))
      (reverseGaugeRoute (W.preliminary y))*star G)=_
  noncomm_ring [hG]

theorem actualFirstPiColorObjective432
    (a:Fin 3)(U:Config n)(W:ActualFramePairRoutes n I J)
    (v:ActualFrameInput n)(z:FrameVec I):
    actualFrameObjective (actualFirstPiColorField432 a U) W
      (actualFirstPiColorInput432 a v) (actualFirstPiColorFrameVec432 a z)=
      actualFrameObjective U W v z:=by
  let G:=fundamental (actualFirstPiColorGroup432 a)
  have hG:star G*G=1:=fund_unitaryL _
  unfold actualFrameObjective
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro o _
  congr 2
  have hneg:(fun c=>-actualFirstPiColorFrameVec432 a z (y,c))=
      (fun c=>actualFirstPiColorSign432 a c*(-z (y,c))) :=by
    funext c
    simp [actualFirstPiColorFrameVec432]
  change traceReal
    (actualFrameExp (fun c=>actualFirstPiColorSign432 a c*z (x,c))*
     actualFramePairMatrix (actualFirstPiColorField432 a U) W
       (actualFirstPiColorInput432 a v) x y o*
     actualFrameExp (fun c=>-actualFirstPiColorFrameVec432 a z (y,c)))=_
  rw [actualFirstPiColorFrameExp432,actualFirstPiColorPairMatrix432,hneg,
    actualFirstPiColorFrameExp432]
  let P:=actualFrameExp (fun c=>z (x,c))*actualFramePairMatrix U W v x y o*
    actualFrameExp (fun c=>-z (y,c))
  have he:
    (G*actualFrameExp (fun c=>z (x,c))*star G)*
    (G*actualFramePairMatrix U W v x y o*star G)*
    (G*actualFrameExp (fun c=>-z (y,c))*star G)=G*P*star G:=by
      dsimp [P]
      noncomm_ring [hG]
  change traceReal (G*actualFrameExp (fun c=>z (x,c))*star G*
    (G*actualFramePairMatrix U W v x y o*star G)*
    (G*actualFrameExp (fun c=>-z (y,c))*star G))=traceReal P
  rw [he]
  unfold traceReal
  rw [Matrix.trace_mul_cycle,←Matrix.mul_assoc,hG,Matrix.one_mul]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstPiColorObjective432
