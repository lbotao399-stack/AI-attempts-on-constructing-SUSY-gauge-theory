import ActualOrdinaryJointGaugeGramUniformHistory432

/-! Exact completed Hessian gauge identity on the concrete joint
physical rows, now with genuine inherited ell summability. It
is an algebraic gateway to the stationary forced inverse; the
uniform quotient coercivity and actual Ward force remain separate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualOrdinaryJointCompletedQGaugeUniform432
    (J:ℕ)(gaugeHs:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J gaugeHs)(hJ:1≤J)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈gaugeHs,κmin≤s.κ)
    (step:ActualOrdinaryHistoryStep)(σfine σout γ3:ℝ)
    (complement:ActualRootBounds)(hσ:0≤σfine)
    (hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (hroot:lift r0=0)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF):
    let row:=actualHistAdjacentRowConstants432 J step.J κmin σfine σout γ3 complement
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    actualOrdinaryJointCompletedQ432 gaugeHs step row data cutF read*
      actualOrdinaryJointRTotMatrix432 step data cutF read=
      (actualOrdinaryJointCompletionL432 step data cutF read)ᵀ*
        actualOrdinaryJointSiteG432 (N:=N) step:=by
  dsimp only
  unfold actualOrdinaryJointCompletedQ432
  rw [Matrix.add_mul,actualOrdinaryJointqGaugeFromUniformHistory432 J gaugeHs hA hJ
    κmin hmin hκ step σfine σout γ3 complement hσ hNM cutC cutF lift r0 σ hcover read,
    Matrix.zero_add,Matrix.mul_assoc,
    actualOrdinaryJointCompletionGaugeFromActual432 step hNM cutC cutF lift r0 σ hcover hroot read]

/-- An actual completed solution with gauge-orthogonal force is
already gauge-normalized. No inverse or new physical force
is introduced here; this applies to the actual stationary cubic
derivative as soon as its Ward source and solve are supplied. -/
theorem actualOrdinaryJointCompletedSolutionHorizontal432
    (J:ℕ)(gaugeHs:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J gaugeHs)(hJ:1≤J)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈gaugeHs,κmin≤s.κ)
    (step:ActualOrdinaryHistoryStep)(σfine σout γ3:ℝ)
    (complement:ActualRootBounds)(hσ:0≤σfine)
    (hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (hroot:lift r0=0)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF)
    (f y:ActualJointTangent432 N M→ℝ)
    (hWard:(actualOrdinaryJointRTotMatrix432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF read)ᵀ *ᵥ f=0)
    (hSolve:actualOrdinaryJointCompletedQ432 gaugeHs step
      (actualHistAdjacentRowConstants432 J step.J κmin σfine σout γ3 complement)
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF read *ᵥ y=f):
    actualOrdinaryJointCompletionL432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF read *ᵥ y=0:=by
  let row:=actualHistAdjacentRowConstants432 J step.J κmin σfine σout γ3 complement
  let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
  let Q:=actualOrdinaryJointCompletedQ432 gaugeHs step row data cutF read
  let R:=actualOrdinaryJointRTotMatrix432 step data cutF read
  let L:=actualOrdinaryJointCompletionL432 step data cutF read
  let G:=actualOrdinaryJointSiteG432 (N:=N) step
  have hQR:Q*R=Lᵀ*G:=actualOrdinaryJointCompletedQGaugeUniform432 J gaugeHs hA hJ κmin hmin hκ
    step σfine σout γ3 complement hσ hNM cutC cutF lift r0 σ hcover hroot read
  have hQt:Qᵀ=Q:=by
    unfold Q actualOrdinaryJointCompletedQ432 actualOrdinaryJointq432
    simp [Matrix.transpose_mul]
  have hGt:Gᵀ=G:=by
    unfold G actualOrdinaryJointSiteG432
    simp [Matrix.transpose_mul]
  have hRQ:Rᵀ*Q=G*L:=by
    have h:=congrArg Matrix.transpose hQR
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,hQt,hGt] using h
  have hGy:G *ᵥ (L *ᵥ y)=0:=by
    rw [Matrix.mulVec_mulVec,←hRQ,←Matrix.mulVec_mulVec,hSolve]
    exact hWard
  have hG:=actualOrdinaryJointSiteGPosDef432 (N:=N) step
  have hInv:G⁻¹*G=1:=Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit)
  change L *ᵥ y=0
  calc
    _=(G⁻¹*G) *ᵥ (L *ᵥ y):=by rw [hInv,Matrix.one_mulVec]
    _=G⁻¹ *ᵥ (G *ᵥ (L *ᵥ y)):=by rw [Matrix.mulVec_mulVec]
    _=0:=by rw [hGy,Matrix.mulVec_zero]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryJointCompletedQGaugeUniform432
#print axioms Step17Source.Occupied.Marked.actualOrdinaryJointCompletedSolutionHorizontal432
