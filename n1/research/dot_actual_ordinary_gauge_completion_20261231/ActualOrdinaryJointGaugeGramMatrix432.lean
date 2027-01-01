import ActualOrdinaryEllPhysicalFiniteLinearity432
import ActualOrdinaryJointCompletionGauge432

/-! Actual full positive stationary row reconstruction and qRtot=0.
Only remaining analytic input is absolute cover summability of
the actual cumulative ell coefficients (to exchange its infinite
signed sum with finite column combination). All other row maps
are the same literal finite physical signed paths and true Q1.
No arbitrary Gram or Ward premise. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualOrdinarySignedPotentialFiniteCombination432 {K:Type}[Fintype K]
    (center:Paper.Lattice N)(h:ActualOrdinaryStationaryChannel)
    (w:K→ℝ)(A:K→FirstStationaryPotential N):
    actualOrdinarySignedPotential center h (fun e=>∑j:K,w j*A j e)=
      fun e=>∑j:K,w j*actualOrdinarySignedPotential center h (A j) e:=by
  funext e
  unfold actualOrdinarySignedPotential
  by_cases hi:h.2 e.1.2 <;> simp [hi,mul_neg,Finset.sum_neg_distrib]

theorem actualOrdinaryStationaryF1FiniteCombination432 {K:Type}[Fintype K]
    (w:K→ℝ)(A:K→FirstStationaryPotential N):
    actualOrdinaryStationaryF1 (fun e=>∑j:K,w j*A j e)=
      fun e=>∑j:K,w j*actualOrdinaryStationaryF1 (A j) e:=by
  funext e
  exact actualStationaryLinearPathFiniteCombination432 w A _ _ _

theorem actualOrdinaryJointStraightFiniteCombination432 {K:Type}[Fintype K]
    (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(w:K→ℝ)(A:K→FirstStationaryPotential N):
    actualOrdinaryJointStraightQ1_432 step data cutF (fun e=>∑j:K,w j*A j e)=
      fun e=>∑j:K,w j*actualOrdinaryJointStraightQ1_432 step data cutF (A j) e:=by
  funext e
  unfold actualOrdinaryJointStraightQ1_432
  calc
    _=(1/(step.L:ℝ)^(4*step.J))*
      ∑d:ActualFirstVariableOffsetChoice step.L step.J,
      ∑j:K,w j*(∑r∈Finset.range step.L,
        A j ((actualOrdinaryJointConnectorPoint432
          (actualOrdinaryJointConnectorStart432 step data cutF e.1 d) e.1.2 r,e.1.2),e.2)):=by
      congr 1
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_comm]
      simp_rw [←Finset.mul_sum]
    _=_:=by
      rw [Finset.sum_comm]
      simp [Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm]

theorem actualOrdinaryJointZ1FiniteCombinationFromActual432 {K:Type}[Fintype K]
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF)
    (w:K→ℝ)(v:K→ActualJointTangent432 N M→ℝ):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    actualOrdinaryJointZ1_432 step data cutF read (fun e=>∑j:K,w j*v j e)=
      fun e=>∑j:K,w j*actualOrdinaryJointZ1_432 step data cutF read (v j) e:=by
  dsimp
  funext e
  unfold actualOrdinaryJointZ1_432
  simp_rw [actualOrdinaryJointCenteredStraightFromActual432 step hNM cutC cutF lift r0 σ hcover read,
    actualOrdinaryJointStraightFiniteCombination432,mul_add,mul_sub,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]

theorem actualOrdinaryJointPositiveRowFiniteCombination432 {K:Type}[Fintype K]
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(hEll:ActualOrdinaryEllCoverAbsSummable432 gaugeHs row)
    (hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF)
    (w:K→ℝ)(v:K→ActualJointTangent432 N M→ℝ):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    actualOrdinaryJointPositiveRow432 gaugeHs step row data cutF read (fun e=>∑j:K,w j*v j e)=
      fun e=>∑j:K,w j*actualOrdinaryJointPositiveRow432 gaugeHs step row data cutF read (v j) e:=by
  dsimp
  funext r
  rcases r with ⟨h,p⟩|b
  · rcases p with p|p
    · simp [actualOrdinaryJointPositiveRow432,actualOrdinarySignedPotentialFiniteCombination432,
        actualOrdinaryStationaryF1FiniteCombination432,Finset.mul_sum,
        mul_assoc,mul_left_comm,mul_comm]
    · simp [actualOrdinaryJointPositiveRow432,actualOrdinarySignedPotentialFiniteCombination432,
        actualOrdinaryStationaryF1FiniteCombination432,actualOrdinaryEll0FiniteCombination432 _ _ hEll,
        Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm]
  · simp [actualOrdinaryJointPositiveRow432,
      actualOrdinaryJointZ1FiniteCombinationFromActual432 step hNM cutC cutF lift r0 σ hcover read,
      Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm]

/-- The actual positive-row matrix really evaluates complete
physical rows, not just arbitrary unit coefficients. -/
theorem actualOrdinaryJointPhysicalColumnsRead432
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(hEll:ActualOrdinaryEllCoverAbsSummable432 gaugeHs row)
    (hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF)
    (v:ActualJointTangent432 N M→ℝ):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    actualOrdinaryJointPhysicalColumns432 gaugeHs step row data cutF read *ᵥ v=
      actualOrdinaryJointPositiveRow432 gaugeHs step row data cutF read v:=by
  dsimp
  let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
  have h:=actualOrdinaryJointPositiveRowFiniteCombination432 gaugeHs step row hEll hNM
    cutC cutF lift r0 σ hcover read v actualJointPhysicalUnit432
  dsimp at h
  rw [actualJointPhysicalUnitExpansion432] at h
  funext e
  unfold Matrix.mulVec dotProduct actualOrdinaryJointPhysicalColumns432
  rw [congrFun h e]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- True q Rtot annihilation on actual finite physical mesh. -/
theorem actualOrdinaryJointqGaugeFromActual432
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(hEll:ActualOrdinaryEllCoverAbsSummable432 gaugeHs row)
    (hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    actualOrdinaryJointq432 gaugeHs step row data cutF read*
      actualOrdinaryJointRTotMatrix432 step data cutF read=0:=by
  dsimp
  let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
  let L:=actualOrdinaryJointPhysicalColumns432 gaugeHs step row data cutF read
  let R:=actualOrdinaryJointRTotMatrix432 step data cutF read
  have hLR:L*R=0:=by
    ext i j
    change (L *ᵥ actualOrdinaryJointRtot432 step data cutF read
      (actualJointPhysicalUnit432 j)) i=0
    unfold L
    rw [actualOrdinaryJointPhysicalColumnsRead432 gaugeHs step row hEll hNM
      cutC cutF lift r0 σ hcover read,
      actualOrdinaryJointPositiveRowsGauge432 gaugeHs step row hNM
        cutC cutF lift r0 σ hcover read]
    rfl
  change (Lᵀ*L)*R=0
  rw [Matrix.mul_assoc,hLR,Matrix.mul_zero]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryJointqGaugeFromActual432
