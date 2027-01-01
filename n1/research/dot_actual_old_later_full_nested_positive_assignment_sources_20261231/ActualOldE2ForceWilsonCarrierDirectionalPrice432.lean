import ActualOldE2ForceLocalNormalizedPrice432

/-! Literal original positive plaquette Wilson local log
carrier under the one actual native physical rotor.
The true local trace derivative receipt comes from the
single stored-edge occurrence in this plaquette's actual
four-link group path. No differentiation of selections.
Source-only. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open XuGap.ActualNativeCollarCompensatedStartup
open scoped Matrix Matrix.L2OpNorm
noncomputable section
variable {n:ℕ}[NeZero n]
variable {D:ActualOldStartupFlagGeometry432 (n:=n)}

theorem actualOldWilsonCarrierRatioDerivative432
    (R:LinkRotation n)(β:ℝ)(U:Config n)(p:OldPlaquetteIndex n)
    (hp:p.2.1<p.2.2)(v:ℝ)
    (hTrace:HasDerivAt (fun τ:ℝ=>
      traceReal (plaquette (R.flow.move τ U) p.1 p.2.1 p.2.2)) v 0):
    actualOldForceCarrierLocal432 (D:=D) R β p U .wilson=
      (((β+2*actualCollarSlope)/2*v:ℝ):ℂ):=by
  have hR:HasDerivAt (fun τ:ℝ=>
      -(β+2*actualCollarSlope)/2*(2-traceReal
        (plaquette (R.flow.move τ U) p.1 p.2.1 p.2.2)))
      ((β+2*actualCollarSlope)/2*v) 0:=by
    convert ((hasDerivAt_const (0:ℝ) (-(β+2*actualCollarSlope)/2)).mul
      ((hasDerivAt_const (0:ℝ) (2:ℝ)).sub hTrace)) using 1 <;> ring
  have hExp:=hR.exp
  have hW:HasDerivAt (fun τ:ℝ=>actualOldWilsonFactor432 β p (R.flow.move τ U))
      (actualOldWilsonFactor432 β p U*(((β+2*actualCollarSlope)/2*v:ℝ):ℂ)) 0:=by
    simpa [actualOldWilsonFactor432,hp,actualChordSquared,R.flow.zero,mul_comm] using hExp.ofReal_comp
  unfold actualOldForceCarrierLocal432 velocity
  rw [hW.deriv]
  have hw:actualOldWilsonFactor432 β p U≠0:=by
    simp [actualOldWilsonFactor432,hp,Real.exp_ne_zero]
  field_simp [hw]

/-- True protected regular bound for its own actual raw
Wilson carrier. A single true incident rotor tangent is
G*A with G the prefix-conjugated signed colorBasis a.
This named trace receipt must use the literal original
plaquette and rotor, never an arbitrary fitted direction. -/
theorem actualOldWilsonCarrierProtectedBound432
    (R:LinkRotation n)(β t:ℝ)(ht:0≤t)(hz:0≤β+2*actualCollarSlope)
    (U:Config n)(p:OldPlaquetteIndex n)(hp:p.2.1<p.2.2)(G:Mat2)
    (hA:‖plaquette U p.1 p.2.1 p.2.2-1‖≤t)
    (hG:‖G‖≤1)(hTr:traceReal G=0)
    (hTrace:HasDerivAt (fun τ:ℝ=>
      traceReal (plaquette (R.flow.move τ U) p.1 p.2.1 p.2.2))
      (traceReal (G*plaquette U p.1 p.2.1 p.2.2)) 0):
    ‖actualOldForceCarrierLocal432 (D:=D) R β p U .wilson‖≤
      (β+2*actualCollarSlope)*t:=by
  rw [actualOldWilsonCarrierRatioDerivative432 R β U p hp _ hTrace,
    Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity)]
  calc
    _≤((β+2*actualCollarSlope)/2)*(2*t):=
      mul_le_mul_of_nonneg_left
        (actualOldForceChordTangentBound432 _ G t ht hA hG hTr) (by positivity)
    _=_:=by ring

end
end XuGap.ActualMicroscopicRowsU01
