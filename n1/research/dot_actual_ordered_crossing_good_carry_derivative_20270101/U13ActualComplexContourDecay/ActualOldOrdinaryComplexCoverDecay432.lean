import ActualOldScalarCoverRebind432
/-! Exact old scalar physical Fourier coefficient, now full complex
norm rather than its real part. Same original four-axis contour and
physical lift, no reality assumption; needed for complex spin ends. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Set Complex MeasureTheory
open scoped BigOperators Interval
theorem actualOldOrdinaryComplexCoverDecay432 (f:HistMomentum→ℂ)(η w C:ℝ)
    (hη:0<η)(hw:η<w)(hC:0≤C)
    (hA:DifferentiableOn ℂ f (actualHistoryComplexBox432 w))
    (hS:ActualPhysicalScalarLocalSeam432 f w)
    (hB:∀p∈actualHistoryComplexBox432 w,‖f p‖≤C)(z:LiftVector):
    ‖actualPhysicalScalarComplexCoeff432 (fun p=>f (fun i=>(p i:ℂ))) z‖≤
      C*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)):=by
  let F:=fun p:Momentum=>Complex.exp (-Complex.I*(dotLift p z:ℂ))*
    f (actualEllPartialPoint432 η z Finset.univ p)
  let V:ℝ:=(2*Real.pi)^4
  have hV:0<V:=by dsimp [V]; positivity
  have hEmpty (p:Momentum):
      actualPhysicalScalarPartialMode432 f η z ∅ p=
        Complex.exp (-Complex.I*(dotLift p z:ℂ))*f (fun i=>(p i:ℂ)):=by
    unfold actualPhysicalScalarPartialMode432 actualPhysicalScalarComplexMode432
    rw [actualEllPartialEmptyPoint432]
    congr 2
    unfold actualEllComplexDot432 dotLift
    push_cast
    rfl
  have hFull (p:Momentum):
      actualPhysicalScalarPartialMode432 f η z Finset.univ p=
        (Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)):ℂ)*F p:=by
    unfold actualPhysicalScalarPartialMode432 actualPhysicalScalarComplexMode432 F
    rw [actualEllAllAxesPhase432,Complex.exp_add,Complex.ofReal_exp]
    push_cast
    ring
  have hShift:=actualPhysicalScalarAllAxesShift432 f η w hη hw hA hS z
  simp_rw [hEmpty,hFull] at hShift
  rw [integral_const_mul] at hShift
  have hNorm (p:Momentum)(hp:p∈physicalMomentumBox):‖F p‖≤C:=by
    unfold F
    rw [norm_mul,Complex.norm_exp]
    have hphase:(-Complex.I*(dotLift p z:ℂ)).re=0:=by simp [Complex.mul_re]
    rw [hphase,Real.exp_zero,one_mul]
    exact hB _ (actualPhysicalScalarPartialBox432 η w hη.le hw z Finset.univ p hp)
  have hi:‖∫p in physicalMomentumBox,F p‖≤C*V:=by
    have h:=norm_setIntegral_le_of_norm_le_const (μ:=volume)
      actualOrdinaryEllBoxFinite432 hNorm
    change ‖∫ p in physicalMomentumBox,F p‖ ≤ C*(volume physicalMomentumBox).toReal at h
    rw [actualOrdinaryEllBoxVolume432] at h
    exact h
  unfold actualPhysicalScalarComplexCoeff432
  rw [hShift]
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤(1/(2*Real.pi)^4:ℝ)),
      abs_of_nonneg (Real.exp_pos _).le]
  rw [←mul_assoc]
  calc
    _≤(1/(2*Real.pi)^4:ℝ)*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))*(C*V):=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _=C*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)):=by
      dsimp [V];field_simp [show (2*Real.pi)^4≠0 by positivity] <;> ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryComplexCoverDecay432
