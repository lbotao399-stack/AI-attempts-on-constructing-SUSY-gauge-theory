import ActualOldPhysicalForceTwoCarrierLiteral432
import ActualOldE2TraceNativeSpinColorPrice432
import ActualOldE1LiteralCloverEntryPrice432

/-! Exact actual force-carrier local physical h
normalization. One original incident positive plaquette
and its genuine selected carrier. No complete density is
multiplied a second time and exceptional derivative stays
in its true final merged K. Source-only. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open XuGap.ActualNativeCollarCompensatedStartup
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {n k:ℕ}[NeZero n]

/-- One actual plaquette circle tangent with its actual
conjugated signed native generator G. This is the literal
single-incidence group product's trace derivative price.
The generator norm and tracelessness come from unitary
conjugation of ±colorBasis; the exact local group tangent
receipt is on the actual rotor, not a variation of flags. -/
theorem actualOldForceChordTangentBound432(A G:Mat2)(t:ℝ)(ht:0≤t)
    (hA:‖A-1‖≤t)(hG:‖G‖≤1)(hTr:traceReal G=0):
    |traceReal (G*A)|≤2*t:=by
  have hEq:traceReal (G*A)=traceReal (G*(A-1)):=by
    unfold traceReal at *
    rw [show G*A=G*(A-1)+G by noncomm_ring,Matrix.trace_add,Complex.add_re,hTr,add_zero]
  rw [hEq]
  let B:=G*(A-1)
  have hB:‖B‖≤t:=by
    refine (norm_mul_le _ _).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) hG).trans hA
  have hTrace:‖Matrix.trace B‖≤2*‖B‖:=by
    refine (norm_sum_le _ _).trans ?_
    calc
      _≤∑i:Fin 2,‖B‖:=Finset.sum_le_sum fun i _=>actualOldFiniteMatrixEntryNorm432 B i i
      _=_:=by simp [Finset.sum_const,nsmul_eq_mul]
  exact (Complex.abs_re_le_norm _).trans (hTrace.trans (by linarith))

variable {D:ActualOldStartupFlagGeometry432 (n:=n)}{x:Site n}

/-- Direct forward actual local physical coefficient bound for
one selected carrier; Cprice is its own proved actual local
scalar price (Wilson z*t, protected collar C*t³, exceptional
literal 1). No density or K replacement inside this local price. -/
theorem actualOldForceForwardLocalWeightedBound432
    (β h t:ℝ)(hβ:0<β)(hh:0<h)(ht:0<t)
    (U:Config n)(α:Fin 2)(ν:Fin 4)(a:Fin 3)(b:Fin 2)
    (p:OldPlaquetteIndex n)(hp:p∈actualOldPhysicalDensityHitRoster (x,ν))
    (C:ActualOldForceCarrier432 D p)(Cprice:ℝ)
    (hC:‖actualOldForceCarrierLocal432 (colorRotation (x,ν) a) β p U C‖≤Cprice):
    h*‖actualOldCompleteRawMarkLocal432 (k:=k) β h t U α
      (.forceForward ν a b p hp C)‖≤(1/(β*t))*Cprice:=by
  simp only [actualOldCompleteRawMarkLocal432,norm_mul,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hβ,abs_of_pos (mul_pos hh ht)]
  norm_num
  calc
    _≤h*(1/(h*t)*1*(2/β)*(1/2)*Cprice):=by
      gcongr
      exact actualOldGammaSpinEntryBound432 ν _ _
    _=_:=by field_simp [hβ.ne',hh.ne',ht.ne'] <;> ring

theorem actualOldForceBackwardLocalWeightedBound432
    (β h t:ℝ)(hβ:0<β)(hh:0<h)(ht:0<t)
    (U:Config n)(α:Fin 2)(ν:Fin 4)(a:Fin 3)(b:Fin 2)(c:Fin 3)
    (p:OldPlaquetteIndex n)(hp:p∈actualOldPhysicalDensityHitRoster (retreat x ν,ν))
    (C:ActualOldForceCarrier432 D p)(Cprice:ℝ)
    (hC:‖actualOldForceCarrierLocal432 (colorRotation (retreat x ν,ν) c) β p U C‖≤Cprice):
    h*‖actualOldCompleteRawMarkLocal432 (k:=k) β h t U α
      (.forceBackward ν a b c p hp C)‖≤(1/(β*t))*Cprice:=by
  simp only [actualOldCompleteRawMarkLocal432,norm_mul,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hβ,abs_of_pos (mul_pos hh ht)]
  norm_num
  calc
    _≤h*(1/(h*t)*1*(2/β)*1*(1/2)*Cprice):=by
      gcongr
      · exact actualOldGammaSpinEntryBound432 ν _ _
      · exact actualOldAdjColorEntryBound432 (U (retreat x ν,ν))⁻¹ a c
    _=_:=by field_simp [hβ.ne',hh.ne',ht.ne'] <;> ring

end
end XuGap.ActualMicroscopicRowsU01
