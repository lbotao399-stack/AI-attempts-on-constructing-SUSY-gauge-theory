import ActualOldOrdinaryGramPhysicalUnitary432
import ActualOldOrdinaryAliasComplexParseval432
import ActualOldOrdinaryGramSparseL2Operator432
/-! Actual complex compressed DFT and its true inverse bounded by
the same diagonal twist, not conjugate transpose on the strip. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped Matrix.Norms.L2Operator BigOperators ComplexConjugate
set_option maxHeartbeats 1500000
def actualOldOrdinaryGramCompressionTwist432(L:ℕ)(p:HistMomentum)(i:ActualOldOrdinaryCompression432 L):ℂ:=
  match i with
  | .inl f=>Complex.exp (Complex.I*(∑i:Fin 4,p i*(actualHistAliasOffset432 L f.val.1 i:ℂ))/(L:ℂ))
  | .inr _=>1
theorem actualOldOrdinaryGramCompressionTwistFactor432(L:ℕ)(hL:0<L)(p:HistMomentum):
    let c:HistMomentum:=0
    let a:=actualOldOrdinaryGramCompressionTwist432 L p
    actualOldOrdinaryCompressionDFT432 L p=diagonal a*actualOldOrdinaryCompressionDFT432 L c ∧
    actualOldOrdinaryCompressionIDFT432 L p=actualOldOrdinaryCompressionIDFT432 L c*diagonal (fun i=>(a i)⁻¹):=by
  let c:HistMomentum:=0
  let a:=actualOldOrdinaryGramCompressionTwist432 L p
  have he(l r:HistAlias L):actualAliasPhysicalPhase432 L p l r=
      Complex.exp (Complex.I*(∑i:Fin 4,p i*(actualHistAliasOffset432 L r i:ℂ))/(L:ℂ))*actualAliasPhysicalPhase432 L c l r:=by
    simp only [←actualOldOrdinaryAliasPhaseExisting432]
    exact actualOldOrdinaryAliasPhaseComplexFactor432 L hL p l r
  constructor
  · ext i j
    rw [Matrix.diagonal_mul]
    cases i <;> cases j
    · simp [actualOldOrdinaryCompressionDFT432,actualOldOrdinarySpinCellDFT432,actualOldOrdinaryCellDFT432,a,
        actualOldOrdinaryGramCompressionTwist432,he,c,mul_ite,mul_div_assoc]
    · simp [actualOldOrdinaryCompressionDFT432]
    · simp [actualOldOrdinaryCompressionDFT432]
    · simp [actualOldOrdinaryCompressionDFT432,a,actualOldOrdinaryGramCompressionTwist432]
  · ext i j
    rw [Matrix.mul_diagonal]
    cases i <;> cases j
    · simp [actualOldOrdinaryCompressionIDFT432,actualOldOrdinarySpinCellIDFT432,actualOldOrdinaryCellIDFT432,a,
        actualOldOrdinaryGramCompressionTwist432,he,c,_root_.mul_inv_rev,ite_mul,div_mul_eq_mul_div,mul_div_assoc,mul_comm,mul_left_comm]
    · simp [actualOldOrdinaryCompressionIDFT432]
    · simp [actualOldOrdinaryCompressionIDFT432]
    · simp [actualOldOrdinaryCompressionIDFT432,a,actualOldOrdinaryGramCompressionTwist432]
theorem actualOldOrdinaryGramCompressionComplexDFT432(L:ℕ)(hL:0<L)(hodd:L%2=1)(p:HistMomentum)
    (w:ℝ)(hw:0≤w)(hy:∀i,|(p i).im|≤w):
    ‖actualOldOrdinaryCompressionDFT432 L p‖≤Real.exp (4*w) ∧
      ‖actualOldOrdinaryCompressionIDFT432 L p‖≤Real.exp (4*w):=by
  let c:HistMomentum:=0
  let a:=actualOldOrdinaryGramCompressionTwist432 L p
  have hc:∀i,conj (c i)=c i:=by intro i;simp [c]
  have hV:=actualOldOrdinaryGramCompressionL2432 L hL c hc
  have hV0:‖actualOldOrdinaryCompressionDFT432 L c‖≤1:=by
    apply actualOldOrdinaryGramOperatorFromVec432 _ _ (by norm_num)
    intro x;rw [(hV x).1,one_mul]
  have hVi0:‖actualOldOrdinaryCompressionIDFT432 L c‖≤1:=by
    apply actualOldOrdinaryGramOperatorFromVec432 _ _ (by norm_num)
    intro x;rw [(hV x).2,one_mul]
  have ha(i:ActualOldOrdinaryCompression432 L):‖a i‖≤Real.exp (4*w):=by
    cases i with
    | inl f=>exact actualOldOrdinaryAliasComplexDiagonalCap432 L hL hodd p f.val.1 w hw hy
    | inr f=>simp [a,actualOldOrdinaryGramCompressionTwist432,Real.one_le_exp,hw]
  have hai(i:ActualOldOrdinaryCompression432 L):‖(a i)⁻¹‖≤Real.exp (4*w):=by
    cases i with
    | inl f=>
      have he:(a (.inl f))⁻¹=Complex.exp (Complex.I*(∑i:Fin 4,(-p) i*(actualHistAliasOffset432 L f.val.1 i:ℂ))/(L:ℂ)):=by
        unfold a actualOldOrdinaryGramCompressionTwist432
        rw [←Complex.exp_neg]
        simp only [Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,mul_neg,neg_div]
      rw [he]
      exact actualOldOrdinaryAliasComplexDiagonalCap432 L hL hodd (-p) f.val.1 w hw
        (fun i=>by simpa using hy i)
    | inr f=>simp [a,actualOldOrdinaryGramCompressionTwist432,Real.one_le_exp,hw]
  have hDiag:‖diagonal a‖≤Real.exp (4*w):=by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 ha
  have hDi:‖diagonal (fun i=>(a i)⁻¹)‖≤Real.exp (4*w):=by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 hai
  obtain ⟨h,h'⟩:=actualOldOrdinaryGramCompressionTwistFactor432 L hL p
  constructor
  · rw [h]
    exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hDiag hV0 (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
  · rw [h']
    exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hVi0 hDi (norm_nonneg _) (by norm_num)).trans_eq (one_mul _))
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramCompressionTwistFactor432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramCompressionComplexDFT432
