import ActualOldScalarBoxContourRebind432

/-! Actual scalar physical cover absolute convergence from the
same literal four-axis box coefficient, actual analytic local
seam and uniform cap on a smaller fixed box. Used by true A0
and true ordinary bare ell, not an auxiliary measure. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Set Complex MeasureTheory
open scoped BigOperators Interval

def actualPhysicalScalarComplexCoeff432 (f:Momentum→ℂ)(z:LiftVector):ℂ:=
  ((1/(2*Real.pi)^4:ℝ):ℂ)*∫p in physicalMomentumBox,
    Complex.exp (-Complex.I*(dotLift p z:ℂ))*f p



theorem actualPhysicalScalarDecayFromBox432 (f:HistMomentum→ℂ)(η w C:ℝ)
    (hη:0<η)(hw:η<w)(hC:0≤C)
    (hA:DifferentiableOn ℂ f (actualHistoryComplexBox432 w))
    (hS:ActualPhysicalScalarLocalSeam432 f w)
    (hB:∀p∈actualHistoryComplexBox432 w,‖f p‖≤C)(z:LiftVector):
    |(actualPhysicalScalarComplexCoeff432 (fun p=>f (fun i=>(p i:ℂ))) z).re|≤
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
  have hRe:(((1/(2*Real.pi)^4:ℝ):ℂ)*
      ((Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)):ℂ)*
      ∫ p in physicalMomentumBox,F p)).re=
      Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))*
        (((1/V:ℝ):ℂ)*∫p in physicalMomentumBox,F p).re:=by
    change (((1/V:ℝ):ℂ)*((Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)):ℂ)*∫ p in physicalMomentumBox,F p)).re = _
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  rw [hRe,abs_mul,abs_of_nonneg (Real.exp_pos _).le,mul_comm C]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤(1/V:ℝ))]
  calc
    _≤(1/V)*(C*V):=mul_le_mul_of_nonneg_left hi (by positivity)
    _=C:=by field_simp [hV.ne'] <;> ring

theorem actualPhysicalScalarCoverAbsFromBox432 (f:HistMomentum→ℂ)(η w C:ℝ)
    (hη:0<η)(hw:η<w)(hC:0≤C)
    (hA:DifferentiableOn ℂ f (actualHistoryComplexBox432 w))
    (hS:ActualPhysicalScalarLocalSeam432 f w)
    (hB:∀p∈actualHistoryComplexBox432 w,‖f p‖≤C):
    Summable (fun z:LiftVector=>|(actualPhysicalScalarComplexCoeff432
      (fun p=>f (fun i=>(p i:ℂ))) z).re|):=by
  apply Summable.of_nonneg_of_le (fun _=>abs_nonneg _)
    (actualPhysicalScalarDecayFromBox432 f η w C hη hw hC hA hS hB)
  have h:=actualOrdinaryEllCoverGeomSummable432 (Real.exp (-η))
    (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hη))
  have he:(fun z:LiftVector=>Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))) =
      (fun z:LiftVector=>(Real.exp (-η))^(actualOrdinaryEllCoverLength432 z)):=by
    funext z
    rw [←Real.exp_nat_mul]
    congr 1
    ring
  have hs:Summable (fun z:LiftVector=>Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))):=by rw [he];exact h
  exact hs.mul_left C


end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPhysicalScalarCoverAbsFromBox432
