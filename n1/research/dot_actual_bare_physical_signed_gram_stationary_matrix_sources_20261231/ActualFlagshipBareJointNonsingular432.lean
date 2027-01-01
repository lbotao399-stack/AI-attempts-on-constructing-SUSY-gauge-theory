import ActualFlagshipBareJointGauge432
import ActualOrdinaryJointCompletedNonsingularUniform432

/-! Exact finite ordinary-only flagship positive completed Q
kernel, no hard2 ell supplier. Actual zero rows force closed
cochain and zero true soft bond, removing harmonic; the actual
gauge completion site matrix kills the final gauge parameter. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualFlagshipBareJointPositiveRowsZeroCoefficients432
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(hc:0<row.cdfine)(hκ:0<step.κ)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(read:ActualOrdinaryJointPatchRead432 step data cutF)
    (v:ActualJointTangent432 N M→ℝ)
    (hz:actualFlagshipBareJointPositiveRow432 gaugeHs step row data cutF read v=0):
    actualOrdinaryStationaryF1 (fun e=>v (.inl e))=0 ∧
      actualOrdinaryJointZ1_432 step data cutF read v=0:=by
  have hs:0<actualOrdinaryStationaryChannelScale:=by
    unfold actualOrdinaryStationaryChannelScale
    rw [actualOrdinaryStationaryChannel_card]
    positivity
  constructor
  · funext e
    have h:=congrFun hz (.inl (actualOrdinaryIdentityChannel432,.inl e))
    change actualOrdinaryStationaryChannelScale*Real.sqrt row.cdfine*
      actualOrdinaryStationaryF1 (actualOrdinarySignedPotential
        (fun _=>(((step.L-1)/2:ℕ):ZMod N.val))
        actualOrdinaryIdentityChannel432 (fun e=>v (.inl e))) e=0 at h
    rw [actualOrdinaryIdentitySignedPotential432] at h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hs.ne' (Real.sqrt_pos.2 hc).ne')
  · funext b
    have h:=congrFun hz (.inr b)
    change Real.sqrt step.κ*actualOrdinaryJointZ1_432 step data cutF read v b=0 at h
    exact (mul_eq_zero.mp h).resolve_left (Real.sqrt_pos.2 hκ).ne'

/-- Full completed-kernel zero implies zero of the two literal
Gram factors, by real sum of squares. No chosen-window precision. -/
theorem actualFlagshipBareJointCompletedKernelRows432
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(read:ActualOrdinaryJointPatchRead432 step data cutF)
    (v:ActualJointTangent432 N M→ℝ)
    (hz:actualFlagshipBareJointCompletedQ432 gaugeHs step row data cutF read *ᵥ v=0):
    actualFlagshipBareJointPhysicalColumns432 gaugeHs step row data cutF read *ᵥ v=0 ∧
      actualOrdinaryJointCompletionL432 step data cutF read *ᵥ v=0:=by
  let A:=actualFlagshipBareJointPhysicalColumns432 gaugeHs step row data cutF read
  let B:=actualOrdinaryJointCompletionL432 step data cutF read
  have hQ:(Aᵀ*A+Bᵀ*B) *ᵥ v=0:=hz
  have hEnergy:(A *ᵥ v) ⬝ᵥ (A *ᵥ v)+(B *ᵥ v) ⬝ᵥ (B *ᵥ v)=0:=by
    rw [XuGap.ActualSixPhysicalRows851.dot_adjoint,Matrix.mulVec_mulVec,
      XuGap.ActualSixPhysicalRows851.dot_adjoint,Matrix.mulVec_mulVec,
      ←dotProduct_add,←Matrix.add_mulVec,hQ,dotProduct_zero]
  have hA:0≤(A *ᵥ v) ⬝ᵥ (A *ᵥ v):=by unfold dotProduct; exact Finset.sum_nonneg (fun i _=>mul_self_nonneg _)
  have hB:0≤(B *ᵥ v) ⬝ᵥ (B *ᵥ v):=by unfold dotProduct; exact Finset.sum_nonneg (fun i _=>mul_self_nonneg _)
  exact ⟨dotProduct_self_eq_zero.mp (by linarith),dotProduct_self_eq_zero.mp (by linarith)⟩

/-- Genuine finite kernel elimination for the actual completed
matrix. The input `hκstep` is the current soft step's actual
positive stiffness; inherited stiffness bounds alone do not give it. -/
theorem actualFlagshipBareJointCompletedKernelTrivialUniform432
    (J:ℕ)(gaugeHs:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J gaugeHs)(hJ:1≤J)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈gaugeHs,κmin≤s.κ)
    (step:ActualOrdinaryHistoryStep)(hκstep:0<step.κ)(σfine σout γ3:ℝ)
    (complement:ActualRootBounds)(hσ:0≤σfine)
    (hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (hroot:lift r0=0)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF):
    let row:=actualBareAdjacentRowConstants432 J step.J κmin σfine σout γ3 complement
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    ∀v:ActualJointTangent432 N M→ℝ,
      actualFlagshipBareJointCompletedQ432 gaugeHs step row data cutF read *ᵥ v=0→v=0:=by
  dsimp only
  intro v hz
  let row:=actualBareAdjacentRowConstants432 J step.J κmin σfine σout γ3 complement
  let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
  have hRow:ActualBareUniformRowChoice432 J κmin row:=
    actualBareAdjacentRowFineChoice432 J step.J κmin σfine σout γ3 complement hmin hσ
  have hEll:=actualFlagshipBareEllCoverAbsFromHistory432 J gaugeHs hA hJ κmin hmin hκ row hRow
  obtain ⟨hRows,hL⟩:=actualFlagshipBareJointCompletedKernelRows432 gaugeHs step row data cutF read v hz
  rw [actualFlagshipBareJointColumnsMulVec432 gaugeHs step row hEll hNM
    cutC cutF lift r0 σ hcover read] at hRows
  obtain ⟨hF,hZ⟩:=actualFlagshipBareJointPositiveRowsZeroCoefficients432
    gaugeHs step row hRow.cdPos hκstep data cutF read v hRows
  obtain ⟨u,hu⟩:=actualOrdinaryJointClosedNoiseIsGauge432 step hNM
    cutC cutF lift r0 σ hcover read v hF hZ
  have hR:actualOrdinaryJointRTotMatrix432 step data cutF read *ᵥ u=v:=by
    rw [actualOrdinaryJointRtotMatrixRead432,hu]
  let G:=actualOrdinaryJointSiteG432 (N:=N) step
  have hG:G*ᵥ u=0:=by
    unfold G
    rw [←actualOrdinaryJointCompletionGaugeFromActual432 step hNM
      cutC cutF lift r0 σ hcover hroot read,
      ←Matrix.mulVec_mulVec,hR,hL]
  have hInv:G⁻¹*G=1:=Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (actualOrdinaryJointSiteGPosDef432 (N:=N) step).isUnit)
  have hu0:u=0:=by
    calc
      _=(G⁻¹*G)*ᵥ u:=by rw [hInv,Matrix.one_mulVec]
      _=G⁻¹*ᵥ(G*ᵥ u):=by rw [Matrix.mulVec_mulVec]
      _=0:=by rw [hG,Matrix.mulVec_zero]
  rw [←hR,hu0,Matrix.mulVec_zero]

theorem actualFlagshipBareJointCompletedDetNonzeroUniform432
    (J:ℕ)(gaugeHs:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J gaugeHs)(hJ:1≤J)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈gaugeHs,κmin≤s.κ)
    (step:ActualOrdinaryHistoryStep)(hκstep:0<step.κ)(σfine σout γ3:ℝ)
    (complement:ActualRootBounds)(hσ:0≤σfine)
    (hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (hroot:lift r0=0)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF):
    let row:=actualBareAdjacentRowConstants432 J step.J κmin σfine σout γ3 complement
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    (actualFlagshipBareJointCompletedQ432 gaugeHs step row data cutF read).det≠0:=by
  dsimp only
  intro hz
  obtain ⟨v,h0,hv⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr hz
  exact h0 (actualFlagshipBareJointCompletedKernelTrivialUniform432 J gaugeHs hA hJ
    κmin hmin hκ step hκstep σfine σout γ3 complement hσ hNM
    cutC cutF lift r0 σ hcover hroot read v hv)

/-- Exact stationary negative force solve of the actual finite
completed matrix. Uniform analytic weighted inverse and actual
cubic force source are distinct from finite determinant. -/
theorem actualFlagshipBareJointCompletedNegativeSolveUniform432
    (J:ℕ)(gaugeHs:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J gaugeHs)(hJ:1≤J)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈gaugeHs,κmin≤s.κ)
    (step:ActualOrdinaryHistoryStep)(hκstep:0<step.κ)(σfine σout γ3:ℝ)
    (complement:ActualRootBounds)(hσ:0≤σfine)
    (hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (hroot:lift r0=0)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF)
    (f:ActualJointTangent432 N M→ℝ):
    let row:=actualBareAdjacentRowConstants432 J step.J κmin σfine σout γ3 complement
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    let Q:=actualFlagshipBareJointCompletedQ432 gaugeHs step row data cutF read
    Q *ᵥ (-(Q⁻¹*ᵥ f))=-f:=by
  dsimp only
  have hd:=actualFlagshipBareJointCompletedDetNonzeroUniform432 J gaugeHs hA hJ
    κmin hmin hκ step hκstep σfine σout γ3 complement hσ hNM
    cutC cutF lift r0 σ hcover hroot read
  rw [Matrix.mulVec_neg,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hd.isUnit,Matrix.one_mulVec]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFlagshipBareJointCompletedDetNonzeroUniform432
