import ActualFlagshipBareDirectFiniteCombination432
import ActualOrdinaryPhysicalCoarseNoisePair432

/-! Actual complete flagship bare positive rows equal their
actual finite unit-column matrix action. The only infinite
interchange is backed by true cumulative bare absolute ell. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualOrdinaryComplexStraightQ1WeightedCombination432 {K:Type}[Fintype K]
    (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(w:K→ℂ)(A:K→actualPhysicalComplexPotential432 N)
    (e:ActualStationaryLink M×Fin 3):
    actualOrdinaryComplexStraightQ1432 step data cutF (fun x=>∑j:K,w j*A j x) e=
      ∑j:K,w j*actualOrdinaryComplexStraightQ1432 step data cutF (A j) e:=by
  unfold actualOrdinaryComplexStraightQ1432
  simp_rw [Finset.mul_sum,mul_assoc,mul_left_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_comm]

theorem actualOrdinaryComplexZ1WeightedCombination432 {K:Type}[Fintype K]
    (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(w:K→ℂ)(A:K→actualPhysicalComplexPotential432 N)
    (X:K→ActualPhysicalComplexCoarseFrame432 M)(e:ActualStationaryLink M×Fin 3):
    actualOrdinaryComplexZ1432 step data cutF (fun x=>∑j:K,w j*A j x)
      (fun x=>∑j:K,w j*X j x) e=∑j:K,w j*actualOrdinaryComplexZ1432 step data cutF (A j) (X j) e:=by
  unfold actualOrdinaryComplexZ1432
  rw [actualOrdinaryComplexStraightQ1WeightedCombination432]
  simp_rw [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]

theorem actualFlagshipBareJointPositiveRowFiniteCombination432 {K:Type}[Fintype K]
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(hAbs:ActualFlagshipBareEllCoverAbs432 steps row)
    (hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF)
    (w:K→ℝ)(V:K→ActualJointTangent432 N M→ℝ)(r:ActualJointPositiveRow432 N M):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    actualFlagshipBareJointPositiveRow432 steps step row data cutF read (fun x=>∑j:K,w j*V j x) r=
      ∑j:K,w j*actualFlagshipBareJointPositiveRow432 steps step row data cutF read (V j) r:=by
  dsimp only
  let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
  let c0:Paper.Lattice N:=fun _=>(((step.L-1)/2:ℕ):ZMod N.val)
  apply Complex.ofReal_injective
  push_cast
  rcases r with ⟨h,r⟩|b
  · rcases r with ⟨x,f,c⟩|⟨x,f,c⟩
    · simp_rw [←actualFlagshipBareDirectPhysicalRealRead432 steps step row data cutF read _ h x (.inl f) c]
      push_cast
      exact actualFlagshipBareDirectRowFiniteCombination432 steps row hAbs c0 h
        (fun j=>(w j:ℂ)) (fun j a=>(V j (.inl a):ℂ)) x (.inl f) c
    · simp_rw [←actualFlagshipBareDirectPhysicalRealRead432 steps step row data cutF read _ h x (.inr f) c]
      push_cast
      exact actualFlagshipBareDirectRowFiniteCombination432 steps row hAbs c0 h
        (fun j=>(w j:ℂ)) (fun j a=>(V j (.inl a):ℂ)) x (.inr f) c
  · simp only [actualFlagshipBareJointPositiveRow432,Complex.ofReal_mul]
    simp_rw [←actualOrdinaryComplexZ1Real432 step hNM cutC cutF lift r0 σ hcover read]
    push_cast
    rw [actualOrdinaryComplexZ1WeightedCombination432]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem actualFlagshipBareJointColumnsMulVec432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(hAbs:ActualFlagshipBareEllCoverAbs432 steps row)
    (hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF)
    (v:ActualJointTangent432 N M→ℝ):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    (actualFlagshipBareJointPhysicalColumns432 steps step row data cutF read).mulVec v=
      actualFlagshipBareJointPositiveRow432 steps step row data cutF read v:=by
  dsimp only
  let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
  funext r
  have hv:(fun i:ActualJointTangent432 N M=>∑j:ActualJointTangent432 N M,v j*actualJointPhysicalUnit432 j i)=v:=by
    funext i
    classical
    simp [actualJointPhysicalUnit432,mul_ite,eq_comm]
  have he:=actualFlagshipBareJointPositiveRowFiniteCombination432 steps step row hAbs
    hNM cutC cutF lift r0 σ hcover read v actualJointPhysicalUnit432 r
  rw [hv] at he
  unfold actualFlagshipBareJointPhysicalColumns432 Matrix.mulVec dotProduct
  simp_rw [mul_comm]
  exact he.symm

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFlagshipBareJointColumnsMulVec432
