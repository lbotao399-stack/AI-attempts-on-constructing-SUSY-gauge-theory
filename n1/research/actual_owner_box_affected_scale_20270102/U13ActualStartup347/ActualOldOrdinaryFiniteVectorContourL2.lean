import ActualOldOrdinaryComplexCoverDecay432
import ActualPhysicalTorusCore432
import Mathlib.Data.Complex.BigOperators
/-! Actual same scalar physical Fourier contour can carry the
finite cell L² norm without summing absolute alias coefficients:
pair with the conjugate coefficient vector, use finite
Cauchy-Schwarz and exact linearity, then cancel sqrt(sum).
No infinite cell sum interchange or fake independent coefficient. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Set Complex MeasureTheory
open scoped BigOperators ComplexConjugate
set_option maxHeartbeats 1400000

theorem actualOldOrdinaryFiniteVectorContourL2 {I:Type*}[Fintype I]
    (f:I→HistMomentum→ℂ)(η w C:ℝ)(hη:0<η)(hw:η<w)(hC:0≤C)
    (hA:∀r,DifferentiableOn ℂ (f r) (actualHistoryComplexBox432 w))
    (hS:∀r,ActualPhysicalScalarLocalSeam432 (f r) w)
    (hB:∀p∈actualHistoryComplexBox432 w,Real.sqrt (∑r:I,‖f r p‖^2)≤C)(d:LiftVector):
    Real.sqrt (∑r:I,‖actualPhysicalScalarComplexCoeff432
      (fun p:Momentum=>f r (fun i=>(p i:ℂ))) d‖^2)≤
      C*Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ)):=by
  classical
  let g:=fun r:I=>actualPhysicalScalarComplexCoeff432 (fun p:Momentum=>f r (fun i=>(p i:ℂ))) d
  let X:=∑r:I,‖g r‖^2
  let F:=fun p:HistMomentum=>∑r:I,conj (g r)*f r p
  have hX:0≤X:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hFa:DifferentiableOn ℂ F (actualHistoryComplexBox432 w):=by
    unfold F
    apply DifferentiableOn.fun_sum
    intro r _
    exact (differentiableOn_const (conj (g r))).mul (hA r)
  have hFs:ActualPhysicalScalarLocalSeam432 F w:=by
    intro p axis hp hp'
    unfold F
    exact Finset.sum_congr rfl (fun r _=>congrArg (fun z=>conj (g r)*z) (hS r p axis hp hp'))
  have hFb(p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w):‖F p‖≤Real.sqrt X*C:=by
    unfold F
    calc
      _≤∑r:I,‖conj (g r)*f r p‖:=norm_sum_le _ _
      _=∑r:I,‖g r‖*‖f r p‖:=by simp only [norm_mul,Complex.norm_conj]
      _≤Real.sqrt X*Real.sqrt (∑r:I,‖f r p‖^2):=Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _≤_:=mul_le_mul_of_nonneg_left (hB p hp) (Real.sqrt_nonneg _)
  have hF:=actualOldOrdinaryComplexCoverDecay432 F η w (Real.sqrt X*C) hη hw
    (by positivity) hFa hFs hFb d
  let E:=fun (p:Momentum)=>(fun i=>(p i:ℂ):HistMomentum)
  let χ:=fun p:Momentum=>Complex.exp (-Complex.I*(dotLift p d:ℂ))
  have hE:Continuous E:=by unfold E;fun_prop
  have hm:∀p∈physicalMomentumBox,E p∈actualHistoryComplexBox432 w:=by
    intro p hp i
    exact ⟨by change |p i|<Real.pi+w;have h:=abs_le.mpr (hp i);linarith,
      by simp [E,show 0<w from lt_trans hη hw]⟩
  have hχ:Continuous χ:=by unfold χ dotLift;fun_prop
  have hInt(r:I):IntegrableOn (fun p:Momentum=>χ p*f r (E p)) physicalMomentumBox:=by
    have hfr:ContinuousOn (fun p:Momentum=>f r (E p)) physicalMomentumBox:=
      (hA r).continuousOn.comp hE.continuousOn hm
    exact (hχ.continuousOn.mul hfr).integrableOn_compact (by rw [actualOrdinaryEllBoxEq432];exact isCompact_Icc)
  have hInt'(r:I):IntegrableOn (fun p:Momentum=>conj (g r)*(χ p*f r (E p))) physicalMomentumBox:=
    (hInt r).const_mul _
  have hcoef:actualPhysicalScalarComplexCoeff432 (fun p:Momentum=>F (E p)) d=
      ∑r:I,conj (g r)*g r:=by
    change ((1/(2*Real.pi)^4:ℝ):ℂ)*(∫p in physicalMomentumBox,χ p*F (E p))=_
    have he(p:Momentum):χ p*F (E p)=∑r:I,conj (g r)*(χ p*f r (E p)):=by
      unfold F
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl;intro r _;ring
    simp_rw [he]
    rw [integral_finsetSum Finset.univ (fun r _=>hInt' r),Finset.mul_sum]
    apply Finset.sum_congr rfl;intro r _
    rw [integral_const_mul]
    change ((1/(2*Real.pi)^4:ℝ):ℂ)*(conj (g r)*(∫p in physicalMomentumBox,χ p*f r (E p)))=
      conj (g r)*(((1/(2*Real.pi)^4:ℝ):ℂ)*(∫p in physicalMomentumBox,χ p*f r (E p)))
    ring
  change ‖actualPhysicalScalarComplexCoeff432 (fun p:Momentum=>F (E p)) d‖≤_ at hF
  rw [hcoef] at hF
  have hreal:(∑r:I,conj (g r)*g r).re=X:=by
    unfold X
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl;intro r _
    rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
  have hXX:X≤Real.sqrt X*C*Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ)):=by
    calc
      X=(∑r:I,conj (g r)*g r).re:=hreal.symm
      _≤‖∑r:I,conj (g r)*g r‖:=Complex.re_le_norm _
      _≤_:=hF
  change Real.sqrt X≤_
  by_cases h0:X=0
  · simp [h0,mul_nonneg hC (Real.exp_pos _).le]
  · have hp:0<Real.sqrt X:=Real.sqrt_pos.2 (lt_of_le_of_ne hX (Ne.symm h0))
    apply le_of_mul_le_mul_left _ hp
    rw [←pow_two,Real.sq_sqrt hX]
    simpa only [mul_assoc] using hXX
end Step17Source.Occupied.Marked

#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryFiniteVectorContourL2
