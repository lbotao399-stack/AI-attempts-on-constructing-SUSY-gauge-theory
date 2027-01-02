import ActualOldNativeOffFlatNoiseDerivativeError432
import ActualOldRegisteredOrdinaryInputCoreUnified432
import Mathlib.Analysis.Calculus.MeanValue
/-! Same original annular noise affine error: exact carry is fixed in
the held fine variable and cancels from the true-minus-affine residual.
The remaining genuine predictor curvature Taylor error is paid by a
second derivative along its actual weak branch and the exact off-flat
first derivative discrepancy. No ideal predictor or new noise energy. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualPhysicalRowsBuild851
  XuGap.ActualSixPhysicalRows851
open scoped Matrix Matrix.Norms.L2Operator
open Set
set_option maxHeartbeats 1000000
noncomputable section

theorem actualOldNativeScalarTaylorBound01432(f f1 f2:ℝ→ℝ)(C:ℝ)(hC:0≤C)
    (h1:∀s∈Icc (0:ℝ) 1,HasDerivAt f (f1 s) s)
    (h2:∀s∈Icc (0:ℝ) 1,HasDerivAt f1 (f2 s) s)
    (hcap:∀s∈Icc (0:ℝ) 1,|f2 s|≤C):
    |f 1-f 0-f1 0|≤C:=by
  have hdiff(s:ℝ)(hs:s∈Icc (0:ℝ) 1):|f1 s-f1 0|≤C:=by
    have h:=norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs=>(h2 s hs).hasDerivWithinAt)
      (fun s hs=>by simpa only [Real.norm_eq_abs] using hcap s (Ico_subset_Icc_self hs))
      s hs
    rw [Real.norm_eq_abs,sub_zero] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hs.2 hC).trans_eq (mul_one _))
  let F:=fun s:ℝ=>f s-f 0-s*f1 0
  have hF:∀s∈Icc (0:ℝ) 1,HasDerivWithinAt F (f1 s-f1 0) (Icc (0:ℝ) 1) s:=by
    intro s hs
    have hh:=((h1 s hs).sub_const (f 0)).sub ((hasDerivAt_id (𝕜:=ℝ) s).mul_const (f1 0))
    rw [one_mul] at hh
    exact hh.hasDerivWithinAt
  have hh:=norm_image_sub_le_of_norm_deriv_le_segment_01' hF
    (fun s hs=>by simpa only [Real.norm_eq_abs] using hdiff s (Ico_subset_Icc_self hs))
  simpa only [F,Real.norm_eq_abs,sub_self,zero_mul,sub_zero,one_mul] using hh

variable {n m:ℕ}[NeZero n][NeZero m]

/-- Literal original registered M and coarse carry are unchanged when
only raw fine U and raw predictor Q vary at fixed copied Ubar,W. -/
theorem actualOldNativeRegisteredHeldPullFixed432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (v:ActualPhysicalRowScalars)(U U0 Ubar:Config n)(W:Config m)(Q Q0:Config m)(R:ℕ)
    (b:InputRow (RegisteredFace n) (RegisteredBond m)):
    pull (registeredOrdinaryInput S step row v U Ubar W Q R).eval b=
      pull (registeredOrdinaryInput S step row v U0 Ubar W Q0 R).eval b:=by
  simp only [pull,carry,Input.eval,physicalRows,registeredOrdinaryInput]

/-- Same actual compact noise curvature along a genuine physical Q
curve, fixed actual coarse W and copied fine Ubar. The affine term uses
its right-trivialized differential at the base, not the full off-flat
curvature derivative. All coarse carry and old row weights are literal.
The C² bound is required on the actual protected weak interval, not just
at its base. -/
theorem actualOldNativeRegisteredAnnularNoiseTaylorPrice432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (v:ActualPhysicalRowScalars)(U:ℝ→Config n)(Ubar:Config n)(W:Config m)(Q:ℝ→Config m)(R:ℕ)
    (e:RegisteredBond m)(c:Fin 3)(A:Mat2)
    (hQ:HasDerivAt (fun s=>fundamental (Q s e)) A 0)
    (C:ℝ)(hC:0≤C)
    (f1 f2:ℝ→ℝ)
    (h1:∀s∈Icc (0:ℝ) 1,
      HasDerivAt (fun u=>curvature (W e*(Q u e)⁻¹) c) (f1 s) s)
    (h2:∀s∈Icc (0:ℝ) 1,HasDerivAt f1 (f2 s) s)
    (hcap:∀s∈Icc (0:ℝ) 1,|f2 s|≤C):
    let X:=fun s=>registeredOrdinaryInput S step row v (U s) Ubar W (Q s) R
    let dq:=A*star (fundamental (Q 0 e))
    let D:=fundamental (W e*(Q 0 e)⁻¹)
    let residual:=fun s=>(X s).eval.noise (e,c)-pull (X s).eval (.inr (e,c))
    let affine:=residual 0-Real.sqrt step.κ*colorCoeff dq c
    |residual 1-affine|≤Real.sqrt step.κ*(C+‖rawTopColorCoeffCLM432 c‖*‖D-1‖*‖dq‖):=by
  intro X dq D residual affine
  let f:=fun s=>curvature (W e*(Q s e)⁻¹) c
  have h0:f1 0=deriv f 0:=(h1 0 (left_mem_Icc.mpr zero_le_one)).deriv.symm
  have ht:=actualOldNativeScalarTaylorBound01432 f f1 f2 C hC h1 h2 hcap
  have herr:=actualOldNativeOffFlatNoiseDerivativeError432 (W e) (fun s=>Q s e) 0 A hQ c
  change |deriv f 0+colorCoeff dq c|≤_ at herr
  have hsum:|f 1-f 0+colorCoeff dq c|≤C+‖rawTopColorCoeffCLM432 c‖*‖D-1‖*‖dq‖:=by
    rw [show f 1-f 0+colorCoeff dq c=(f 1-f 0-f1 0)+(f1 0+colorCoeff dq c) by ring]
    exact (abs_add_le _ _).trans (add_le_add ht (by rw [h0];exact herr))
  have he:residual 1-affine=Real.sqrt step.κ*(f 1-f 0+colorCoeff dq c):=by
    unfold residual affine
    rw [actualOldNativeRegisteredHeldPullFixed432 S step row v (U 1) (U 0) Ubar W (Q 1) (Q 0) R]
    change Real.sqrt step.κ*f 1-_-(Real.sqrt step.κ*f 0-_-Real.sqrt step.κ*colorCoeff dq c)=_
    ring
  rw [he,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScalarTaylorBound01432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredHeldPullFixed432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredAnnularNoiseTaylorPrice432
