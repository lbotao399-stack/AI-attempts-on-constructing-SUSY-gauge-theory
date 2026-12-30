import OriginalActualFrameAnalyticObjective851
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecificLimits.Normed

set_option maxRecDepth 8000
set_option maxHeartbeats 700000
namespace XuGap.ActualFrameImplicit851
open ActualFiniteSU2OverlapU01 ActualFrameAnalyticObjective851
open scoped Matrix BigOperators ContDiff Topology
noncomputable section
local instance : NormedRing Mat2 := Matrix.linftyOpNormedRing
local instance : NormedAlgebra ℝ Mat2 := Matrix.linftyOpNormedAlgebra
variable {S A P:Type} [Fintype A] [Fintype P] [DecidableEq A]

abbrev X (A:Type) := A→ℝ
abbrev Y (P:Type) := P→Mat2

/-- Actual chart Jacobian/Hessian is read from the same actual
exponential objective force, holding all true pair coefficients W. -/
def actualHess (B:S→A→Fin 3→ℝ) (l r:P→S) (w:P→ℝ)
    (p:Arg A P) : X A→L[ℝ] X A :=
  (fderiv ℝ (frameForce B l r w) p).comp (ContinuousLinearMap.inl ℝ (X A) (Y P))

/-- True mixed force derivative, striking actual W coefficients. -/
def actualMixed (B:S→A→Fin 3→ℝ) (l r:P→S) (w:P→ℝ)
    (p:Arg A P) : Y P→L[ℝ] X A :=
  (fderiv ℝ (frameForce B l r w) p).comp (ContinuousLinearMap.inr ℝ (X A) (Y P))

/-- Exact Neumann inverse of the actual Hessian whenever the
normalized perturbation from the true flat scalar is small. -/
theorem actualHess_unit (B:S→A→Fin 3→ℝ) (l r:P→S) (w:P→ℝ)
    (p:Arg A P) (lam:ℝ) (hlam:lam≠0)
    (h:‖(1:X A→L[ℝ] X A)-lam⁻¹ • actualHess B l r w p‖<1) :
    IsUnit (actualHess B l r w p) := by
  have hU:=isUnit_one_sub_of_norm_lt_one h
  have hh:(1:X A→L[ℝ] X A)-(1-lam⁻¹ • actualHess B l r w p)=lam⁻¹ • actualHess B l r w p:=by abel
  rw [hh] at hU
  have h' := IsUnit.smul (Units.mk0 lam hlam) hU
  change IsUnit (lam • (lam⁻¹ • actualHess B l r w p)) at h'
  simpa [smul_inv_smul₀ hlam] using h'

/-- In the actual finite chart, invertibility above follows
continuously from its exact flat scalar pair-Hessian identity,
rather than from an assumed independently fitted precision. -/
theorem actualHess_nearFlat (B:S→A→Fin 3→ℝ) (l r:P→S) (w:P→ℝ)
    (p0:Arg A P) (lam:ℝ) (hlam:lam≠0)
    (h0:actualHess B l r w p0 = lam • 1) :
    ∀ᶠ p in 𝓝 p0, ‖(1:X A→L[ℝ] X A)-lam⁻¹ • actualHess B l r w p‖ < 1 := by
  have hf:Continuous (fun p=>actualHess B l r w p):=
    (((ContinuousLinearMap.compL ℝ (X A) (Arg A P) (X A)).flip (ContinuousLinearMap.inl ℝ (X A) (Y P))).continuous.comp
      ((frameForce_smooth B l r w).continuous_fderiv (by simp)))
  have hc:Continuous (fun p=>‖(1:X A→L[ℝ] X A)-lam⁻¹ • actualHess B l r w p‖):=
    (continuous_const.sub (hf.const_smul lam⁻¹)).norm
  apply (hc.continuousAt.eventually_lt continuousAt_const)
  simp [h0,inv_smul_smul₀ hlam]

end
end XuGap.ActualFrameImplicit851
#print axioms XuGap.ActualFrameImplicit851.actualHess_unit
#print axioms XuGap.ActualFrameImplicit851.actualHess_nearFlat
