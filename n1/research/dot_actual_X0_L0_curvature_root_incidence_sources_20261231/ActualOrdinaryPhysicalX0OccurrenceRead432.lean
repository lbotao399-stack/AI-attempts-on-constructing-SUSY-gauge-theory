import ActualOrdinaryPhysicalX0OccurrenceMatrix432
import ActualOrdinaryPhysicalX0Mesh432

/-! The physical signed occurrence matrices evaluate the actual
centered pair-response row on arbitrary fine link fields at the
true original stationary rectangle. This is the exact row
producer/rebind for the positive pre-sum Schur estimate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
variable {N M:ℕ+}

theorem actualPhysicalOccurrenceMatrixRowAction432 {K R C:Type}[Fintype K][Fintype C]
    [DecidableEq R][DecidableEq C](src:K→R)(dst:K→C)(sgn:K→ℂ)(w:ℝ)(u:C→ℂ)(r:R):
    (actualPhysicalOccurrenceMatrix432 src dst sgn w).mulVec u r=
      (w:ℂ)*∑k:{q:K//src q=r},sgn k.val*u (dst k.val):=by
  classical
  rw [actualPhysicalOccurrenceMatrixAction432]
  congr 1
  rw [←Finset.sum_filter,←Finset.sum_subtype_eq_sum_filter]

theorem actualX0FirstBankAction432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(cutC:Paper.Lattice M)(cutF:Paper.Lattice N)
    (σ:Paper.Lattice M→FrameOrder)(A:actualPhysicalComplexPotential432 N)(x:Paper.Lattice N)(c:Fin 3):
    let data:=actualOrdinaryStationaryRectangleData432 step hNM cutC σ
    let y:=actualOrdinaryJointParent432 step x
    let a:=actualOrdinaryStationaryRectangleCentralMember432 step x
    (actualX0FirstOccurrenceMatrix432 (M:=M) step).mulVec (fun e=>A (e,c)) x=
      actualOrdinaryComplexPairAverage432 step data cutF A y a c:=by
  dsimp only
  let data:=actualOrdinaryStationaryRectangleData432 step hNM cutC σ
  let y:=actualOrdinaryJointParent432 (M:=M) step x
  let a:=actualOrdinaryStationaryRectangleCentralMember432 step x
  let n:=ActualStationarySide432 step
  let R:=actualOrdinaryStationaryPatchRadius432 step
  let rt:=actualSmoothRoot (N:=N) step.L y
  unfold actualX0FirstOccurrenceMatrix432
  rw [actualPhysicalOccurrenceMatrixRowAction432]
  rw [←(actualX0FirstRowFiberEquiv432 step x).symm.sum_comp]
  rw [Fintype.sum_sigma']
  simp_rw [Fintype.sum_sigma']
  change (actualX0FirstBankWeight432 step:ℂ)*
      (∑b:ActualOrdinaryStationaryRectangle432 step,∑π:FrameOrder,∑i:Fin 4,
        ∑k:ActualRectAxisOccurrence432 n a b i,
          actualRectPhysicalOccurrenceRead432 n R π a b i k rt A c)=_
  have hSum:(∑b:ActualOrdinaryStationaryRectangle432 step,∑π:FrameOrder,∑i:Fin 4,
      ∑k:ActualRectAxisOccurrence432 n a b i,
        actualRectPhysicalOccurrenceRead432 n R π a b i k rt A c)=
      ∑b:ActualOrdinaryStationaryRectangle432 step,∑π:FrameOrder,∑t:Fin 4,
      ∑k:ActualRectAxisOccurrence432 n a b (π t),
        actualRectPhysicalOccurrenceRead432 n R π a b (π t) k rt A c:=by
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro π _
    exact (π.sum_comp _).symm
  rw [hSum]
  simp_rw [←actualRectPairOccurrencePhysicalRead432]
  unfold actualOrdinaryComplexPairAverage432 data actualOrdinaryStationaryRectangleData432
  simp_rw [actualOrdinaryPatchSiteLift432]
  dsimp [actualOrdinaryPredictorDataFromPatches,actualOrderedFrameTable]
  have hCard:Fintype.card (ActualOrdinaryStationaryRectangle432 step)=n^4:=by
    simp [ActualOrdinaryStationaryRectangle432,n,ActualStationarySide432,Fintype.card_fun]
  have hOrder:Fintype.card FrameOrder=24:=by decide
  rw [hCard,hOrder]
  unfold actualX0FirstBankWeight432 actualOrdinaryStationaryRectangleLift432 actualRectRelativeLift432
  push_cast
  rfl

theorem actualX0MeanBankAction432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(cutC:Paper.Lattice M)(cutF:Paper.Lattice N)
    (σ:Paper.Lattice M→FrameOrder)(A:actualPhysicalComplexPotential432 N)(x:Paper.Lattice N)(c:Fin 3):
    let data:=actualOrdinaryStationaryRectangleData432 step hNM cutC σ
    let y:=actualOrdinaryJointParent432 step x
    (actualX0MeanOccurrenceMatrix432 (M:=M) step).mulVec (fun e=>A (e,c)) x=
      actualOrdinaryComplexPairMean432 step data cutF A y c:=by
  dsimp only
  let data:=actualOrdinaryStationaryRectangleData432 step hNM cutC σ
  let y:=actualOrdinaryJointParent432 (M:=M) step x
  let n:=ActualStationarySide432 step
  let R:=actualOrdinaryStationaryPatchRadius432 step
  let rt:=actualSmoothRoot (N:=N) step.L y
  unfold actualX0MeanOccurrenceMatrix432
  rw [actualPhysicalOccurrenceMatrixRowAction432]
  rw [←(actualX0MeanRowFiberEquiv432 step x).symm.sum_comp]
  simp_rw [Fintype.sum_sigma']
  change (actualX0MeanBankWeight432 step:ℂ)*
      (∑d:ActualFirstVariableOffsetChoice step.L step.J,
        ∑b:ActualOrdinaryStationaryRectangle432 step,∑π:FrameOrder,∑i:Fin 4,
        ∑k:ActualRectAxisOccurrence432 n (actualStationarySampleMember432 step d) b i,
          actualRectPhysicalOccurrenceRead432 n R π (actualStationarySampleMember432 step d)
            b i k rt A c)=_
  have hSum(d:ActualFirstVariableOffsetChoice step.L step.J):
      (∑b:ActualOrdinaryStationaryRectangle432 step,∑π:FrameOrder,∑i:Fin 4,
        ∑k:ActualRectAxisOccurrence432 n (actualStationarySampleMember432 step d) b i,
          actualRectPhysicalOccurrenceRead432 n R π (actualStationarySampleMember432 step d) b i k rt A c)=
      ∑b:ActualOrdinaryStationaryRectangle432 step,∑π:FrameOrder,∑t:Fin 4,
      ∑k:ActualRectAxisOccurrence432 n (actualStationarySampleMember432 step d) b (π t),
        actualRectPhysicalOccurrenceRead432 n R π (actualStationarySampleMember432 step d) b (π t) k rt A c:=by
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro π _
    exact (π.sum_comp _).symm
  simp_rw [hSum,←actualRectPairOccurrencePhysicalRead432]
  unfold actualOrdinaryComplexPairMean432 actualOrdinaryComplexPairAverage432
  simp_rw [actualRectangleDataSampleMember432]
  unfold data actualOrdinaryStationaryRectangleData432
  simp_rw [actualOrdinaryPatchSiteLift432]
  dsimp [actualOrdinaryPredictorDataFromPatches,actualOrderedFrameTable]
  have hCard:Fintype.card (ActualOrdinaryStationaryRectangle432 step)=n^4:=by
    simp [ActualOrdinaryStationaryRectangle432,n,ActualStationarySide432,Fintype.card_fun]
  have hOrder:Fintype.card FrameOrder=24:=by decide
  rw [hCard,hOrder]
  unfold actualX0MeanBankWeight432 actualOrdinaryStationaryRectangleLift432 actualRectRelativeLift432
  push_cast
  rw [←Finset.mul_sum]
  ring

theorem actualX0CenteredOccurrenceMatrixRead432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(cutC:Paper.Lattice M)(cutF:Paper.Lattice N)
    (σ:Paper.Lattice M→FrameOrder)(A:actualPhysicalComplexPotential432 N)(x:Paper.Lattice N)(c:Fin 3):
    let data:=actualOrdinaryStationaryRectangleData432 step hNM cutC σ
    let read:=actualOrdinaryStationaryRectangleRead432 step hNM cutC cutF σ
    (actualX0CenteredOccurrenceMatrix432 (M:=M) step).mulVec (fun e=>A (e,c)) x=
      actualOrdinaryComplexPairX432 step data cutF read A 0 (x,c):=by
  dsimp only
  unfold actualX0CenteredOccurrenceMatrix432
  rw [Matrix.sub_mulVec,Pi.sub_apply,actualX0FirstBankAction432 step hNM cutC cutF σ,
    actualX0MeanBankAction432 step hNM cutC cutF σ]
  unfold actualOrdinaryComplexPairX432 actualOrdinaryStationaryRectangleRead432
  simp

theorem actualX0CenteredPhysicalSchur432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(hJ:0<step.J)(cutC:Paper.Lattice M)(cutF:Paper.Lattice N)
    (σ:Paper.Lattice M→FrameOrder)(A:actualPhysicalComplexPotential432 N)(c:Fin 3):
    let data:=actualOrdinaryStationaryRectangleData432 step hNM cutC σ
    let read:=actualOrdinaryStationaryRectangleRead432 step hNM cutC cutF σ
    (∑x:Paper.Lattice N,‖actualOrdinaryComplexPairX432 step data cutF read A 0 (x,c)‖^2)≤
      16*((ActualStationarySide432 step-1:ℕ):ℝ)*(ActualStationarySide432 step:ℝ)*
        ((2*step.J+6:ℕ):ℝ)^4*∑e:Paper.Lattice N×Fin 4,‖A (e,c)‖^2:=by
  dsimp only
  simp_rw [←actualX0CenteredOccurrenceMatrixRead432 step hNM cutC cutF σ]
  exact actualX0CenteredOccurrenceSchur432 step hNM hJ (fun e=>A (e,c))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualX0CenteredPhysicalSchur432
