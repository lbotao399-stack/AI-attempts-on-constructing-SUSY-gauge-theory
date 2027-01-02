import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic
/-! Exact scalar bookkeeping of the ORIGINAL active bare-Haar
Gaussian change and the installed residual factors. The physical
partition has exp(−Ftotal) and sg^{-nFro}. Local determinant and
frozen factors already in the installed owner/background source
are inserted ONCE; only the remaining determinant Ftail=Ftotal−Floc
is left outside, and the affine ratio has q/2−β ΔAff. No independent
law or cancellation of complex coupling tilt. -/
noncomputable section
namespace Step17Source.Occupied.Marked
theorem actualOldNativeGaussianBareResidualDetCancellation432
    (base partition bare haar sgPow:ℂ)(β:ℂ)(dAff q Floc Ftotal:ℝ)
    (hPart:partition=base*sgPow*Complex.exp (-(Ftotal:ℂ))):
    partition*Complex.exp ((q:ℂ)/2)*haar*bare=
      base*(bare*Complex.exp (β*(dAff:ℂ))*Complex.exp (-(Floc:ℂ))*sgPow*haar)*
        Complex.exp ((q:ℂ)/2-β*(dAff:ℂ))*Complex.exp (-((Ftotal-Floc:ℝ):ℂ)):=by
  rw [hPart]
  push_cast
  rw [Complex.exp_sub]
  have h1:Complex.exp (β*(dAff:ℂ))≠0:=Complex.exp_ne_zero _
  have h3:Complex.exp (-(Floc:ℂ))≠0:=Complex.exp_ne_zero _
  have h4:Complex.exp (-((Ftotal:ℂ)-(Floc:ℂ)))=
      Complex.exp (-(Ftotal:ℂ))/Complex.exp (-(Floc:ℂ)):=by
    rw [show -((Ftotal:ℂ)-(Floc:ℂ))=-(Ftotal:ℂ)-(-(Floc:ℂ)) by ring,Complex.exp_sub]
  rw [h4]
  field_simp [h1,h3] <;> ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeGaussianBareResidualDetCancellation432
