import ActualNativePathCommonJetEnvelope432
import Mathlib.Analysis.Complex.Exponential
namespace Step17Source.Occupied.Marked
open scoped BigOperators ENNReal Matrix
noncomputable section
set_option quotPrecheck false
variable {I J Read:Type}
def actualNativeFlatScalarWordJetEnvelope432
    (A:ActualCountableColorPath I J Read)(K:ℝ)(hK:0≤K)(ell:∀i j,A.Path i j→ℕ):
    ActualNativeCommonPathJetEnvelope432 A where
  e0 i j p _ _:=‖A.coeff i j p 0 0‖
  e1 i j p _ _:=‖A.coeff i j p 0 0‖*(K*(1+(ell i j p:ℝ))^2)
  e2 i j p _ _:=‖A.coeff i j p 0 0‖*(K*(1+(ell i j p:ℝ))^2)
  pos0 i j p c d:=norm_nonneg _
  pos1 i j p c d:=by positivity
  pos2 i j p c d:=by positivity
theorem actualNativeFlatScalarWordEnvelopeRow432
    (A:ActualCountableColorPath I J Read)(b:∀i j,A.Path i j→ℝ)(hb:∀i j p,0≤b i j p)
    (i:I)(c:Fin 3):
    actualOldNativeColorPathRowPrice432 (actualNativePathEnvelopePriceBank432 A (fun i j p _ _=>b i j p)) (i,c)=
      3*∑'j:J,∑'p:A.Path i j,ENNReal.ofReal (A.weight i j p*b i j p):=by
  unfold actualOldNativeColorPathRowPrice432 actualOldNativeColorPathMatrixPrice432
    actualOldNativeColorPathEntryPrice432 actualNativePathEnvelopePriceBank432 actualNativePathWithCoeff432 actualNativeEnvelopeComplex432
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb _ _ _)]
  rw [ENNReal.tsum_prod']
  simp only [tsum_fintype,Finset.sum_const,Fintype.card_fin,nsmul_eq_mul]
  exact ENNReal.tsum_mul_left
theorem actualNativeFlatScalarWordEnvelopeCol432
    (A:ActualCountableColorPath I J Read)(b:∀i j,A.Path i j→ℝ)(hb:∀i j p,0≤b i j p)
    (j:J)(d:Fin 3):
    actualOldNativeColorPathColPrice432 (actualNativePathEnvelopePriceBank432 A (fun i j p _ _=>b i j p)) (j,d)=
      3*∑'i:I,∑'p:A.Path i j,ENNReal.ofReal (A.weight i j p*b i j p):=by
  unfold actualOldNativeColorPathColPrice432 actualOldNativeColorPathMatrixPrice432
    actualOldNativeColorPathEntryPrice432 actualNativePathEnvelopePriceBank432 actualNativePathWithCoeff432 actualNativeEnvelopeComplex432
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb _ _ _)]
  rw [ENNReal.tsum_prod']
  simp only [tsum_fintype,Finset.sum_const,Fintype.card_fin,nsmul_eq_mul]
  exact ENNReal.tsum_mul_left
theorem actualOldNativeLengthSquareContourReserve432 (s a l:ℝ)(hs:0<s)(hl:0≤l):
    (1+l)^2*Real.exp (a*l)≤(2*Real.exp s/s^2)*Real.exp ((a+s)*l):=by
  have hq:=Real.quadratic_le_exp_of_nonneg (x:=s*(1+l)) (by positivity)
  have h:=show (s*(1+l))^2≤2*Real.exp (s*(1+l)) by nlinarith
  have hh:(1+l)^2≤2*Real.exp (s*(1+l))/s^2:=by
    apply (le_div_iff₀ (sq_pos_of_pos hs)).mpr
    nlinarith only [h]
  calc
    _≤(2*Real.exp (s*(1+l))/s^2)*Real.exp (a*l):=mul_le_mul_of_nonneg_right hh (Real.exp_nonneg _)
    _=(2*Real.exp s/s^2)*Real.exp ((a+s)*l):=by
      rw [show s*(1+l)=s+s*l by ring,Real.exp_add,show (a+s)*l=s*l+a*l by ring,Real.exp_add]
      ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativeFlatScalarWordEnvelopeRow432
#print axioms Step17Source.Occupied.Marked.actualNativeFlatScalarWordEnvelopeCol432
#print axioms Step17Source.Occupied.Marked.actualOldNativeLengthSquareContourReserve432
