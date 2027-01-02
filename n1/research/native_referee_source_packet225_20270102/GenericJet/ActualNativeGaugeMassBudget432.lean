import ActualNativeCommonLabelDifferenceBudget432
import ActualNativeFlatScalarWordJetEnvelope432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
variable {I J Read:Type}

def actualNativeGaugeMassEnvelope432(A:ActualCountableColorPath I J Read)(b:∀i j,A.Path i j→ActualNativeRealColorEnvelope432):
    ∀i j,A.Path i j→ActualNativeRealColorEnvelope432:=fun i j p _ _=>∑c:Fin 3,∑d:Fin 3,b i j p c d

theorem actualNativeGaugeMassBudget432(A:ActualCountableColorPath I J Read)(b:∀i j,A.Path i j→ActualNativeRealColorEnvelope432)
    (hb:∀i j p c d,0≤b i j p c d)(R:ℝ≥0∞)
    (hR:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A b) R):
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A (actualNativeGaugeMassEnvelope432 A b)) (9*R):=by
  let f:=fun i j p=>∑c:Fin 3,∑d:Fin 3,b i j p c d
  have hf:∀i j p,0≤f i j p:=fun i j p=>Finset.sum_nonneg (fun c _=>Finset.sum_nonneg (fun d _=>hb i j p c d))
  have hEntry (i:I)(j:J)(p:A.Path i j):ENNReal.ofReal (A.weight i j p*f i j p)=
      ∑'a:Fin 3,∑'d:Fin 3,ENNReal.ofReal (A.weight i j p*b i j p a d):=by
    dsimp [f]
    rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun a _=>mul_nonneg (A.weight_nonneg i j p) (Finset.sum_nonneg (fun d _=>hb i j p a d)))]
    simp_rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun d _=>mul_nonneg (A.weight_nonneg i j p) (hb i j p _ d)),tsum_fintype]
  have hRow(i:I):(∑'j:J,∑'p:A.Path i j,ENNReal.ofReal (A.weight i j p*f i j p))=
      ∑'a:Fin 3,actualOldNativeColorPathRowPrice432 (actualNativePathEnvelopePriceBank432 A b) (i,a):=by
    calc
      _=∑'j:J,∑'a:Fin 3,∑'d:Fin 3,∑'p:A.Path i j,ENNReal.ofReal (A.weight i j p*b i j p a d):=by
        apply tsum_congr;intro j
        simp_rw [hEntry]
        rw [ENNReal.tsum_comm]
        apply tsum_congr;intro a
        exact ENNReal.tsum_comm
      _=∑'a:Fin 3,∑'j:J,∑'d:Fin 3,∑'p:A.Path i j,ENNReal.ofReal (A.weight i j p*b i j p a d):=ENNReal.tsum_comm
      _=_:=by
        apply tsum_congr;intro a
        unfold actualOldNativeColorPathRowPrice432 actualOldNativeColorPathMatrixPrice432 actualOldNativeColorPathEntryPrice432
          actualNativePathEnvelopePriceBank432 actualNativePathWithCoeff432 actualNativeEnvelopeComplex432
        simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb _ _ _ _ _)]
        rw [ENNReal.tsum_prod']
  have hCol(j:J):(∑'i:I,∑'p:A.Path i j,ENNReal.ofReal (A.weight i j p*f i j p))=
      ∑'d:Fin 3,actualOldNativeColorPathColPrice432 (actualNativePathEnvelopePriceBank432 A b) (j,d):=by
    calc
      _=∑'i:I,∑'d:Fin 3,∑'a:Fin 3,∑'p:A.Path i j,ENNReal.ofReal (A.weight i j p*b i j p a d):=by
        apply tsum_congr;intro i
        simp_rw [hEntry]
        rw [ENNReal.tsum_comm]
        have h:(∑'a:Fin 3,∑'p:A.Path i j,∑'d:Fin 3,ENNReal.ofReal (A.weight i j p*b i j p a d))=
            ∑'a:Fin 3,∑'d:Fin 3,∑'p:A.Path i j,ENNReal.ofReal (A.weight i j p*b i j p a d):=by
          apply tsum_congr;intro a; exact ENNReal.tsum_comm
        rw [h,ENNReal.tsum_comm]
      _=∑'d:Fin 3,∑'i:I,∑'a:Fin 3,∑'p:A.Path i j,ENNReal.ofReal (A.weight i j p*b i j p a d):=ENNReal.tsum_comm
      _=_:=by
        apply tsum_congr;intro d
        unfold actualOldNativeColorPathColPrice432 actualOldNativeColorPathMatrixPrice432 actualOldNativeColorPathEntryPrice432
          actualNativePathEnvelopePriceBank432 actualNativePathWithCoeff432 actualNativeEnvelopeComplex432
        simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb _ _ _ _ _)]
        rw [ENNReal.tsum_prod']
  constructor
  · rintro ⟨i,c⟩
    change actualOldNativeColorPathRowPrice432 (actualNativePathEnvelopePriceBank432 A (fun i j p _ _=>f i j p)) (i,c)≤_
    rw [actualNativeFlatScalarWordEnvelopeRow432 A f hf,hRow]
    calc
      _≤3*(∑'a:Fin 3,R):=mul_le_mul_left' (ENNReal.tsum_le_tsum (fun a=>hR.1 (i,a))) _
      _=9*R:=by simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring
  · rintro ⟨j,d⟩
    change actualOldNativeColorPathColPrice432 (actualNativePathEnvelopePriceBank432 A (fun i j p _ _=>f i j p)) (j,d)≤_
    rw [actualNativeFlatScalarWordEnvelopeCol432 A f hf,hCol]
    calc
      _≤3*(∑'d:Fin 3,R):=mul_le_mul_left' (ENNReal.tsum_le_tsum (fun d=>hR.2 (j,d))) _
      _=9*R:=by simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring

/-- Literal endpoint matrix multiplication with entry norms at most
one does not require a common choice of endpoint frames across labels.
The factor nine pays all color sums before the complete path sum. -/
theorem actualNativeEndpointGaugeMassEntry432(L R M:ActualColorBlock)(b:ActualNativeRealColorEnvelope432)(ε:ℝ)(hε:0≤ε)
    (hb:∀a d,0≤b a d)(hL:∀a d,‖L a d‖≤1)(hR:∀a d,‖R a d‖≤1)
    (hM:∀a d,‖M a d‖≤ε*b a d)(c d:Fin 3):
    ‖(L*M*R) c d‖≤ε*(∑a:Fin 3,∑b':Fin 3,b a b'):=by
  simp only [Matrix.mul_apply,Finset.sum_mul]
  calc
    _≤∑b':Fin 3,‖∑a:Fin 3,L c a*M a b'*R b' d‖:=norm_sum_le _ _
    _≤∑b':Fin 3,∑a:Fin 3,‖L c a*M a b'*R b' d‖:=Finset.sum_le_sum (fun b' _=>norm_sum_le _ _)
    _≤∑b':Fin 3,∑a:Fin 3,ε*b a b':=by
      apply Finset.sum_le_sum;intro b' _;apply Finset.sum_le_sum;intro a _
      simp only [norm_mul]
      have hm:0≤ε*b a b':=mul_nonneg hε (hb a b')
      calc
        _≤(1*(ε*b a b'))*1:=mul_le_mul (mul_le_mul (hL c a) (hM a b') (norm_nonneg _) (by norm_num)) (hR b' d) (norm_nonneg _) (by positivity)
        _=_:=by ring
    _=ε*(∑a:Fin 3,∑b':Fin 3,b a b'):=by rw [Finset.sum_comm,Finset.mul_sum]; simp_rw [Finset.mul_sum]
#print axioms actualNativeGaugeMassBudget432
#print axioms actualNativeEndpointGaugeMassEntry432
end
end Step17Source.Occupied.Marked
