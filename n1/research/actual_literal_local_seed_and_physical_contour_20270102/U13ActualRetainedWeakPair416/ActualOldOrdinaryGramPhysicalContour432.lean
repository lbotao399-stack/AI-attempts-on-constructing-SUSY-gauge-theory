import ActualOldOrdinaryGramAliasContourUniform432
import ActualOldOrdinaryGramCompressionComplexDFT432
import ActualOldOrdinaryGramInverseIntertwine432
/-! Same original literal reconstructed physical mixed Gram contour
inverse, true complex compressed DFT transport and both inverse
factors. Uniform c(J)/L² width and O_J(L²) price. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped Matrix.Norms.L2Operator BigOperators
set_option maxHeartbeats 1800000
theorem actualOldOrdinaryGramPhysicalContour432(J:ℕ):
  ∃η M K:ℝ,0<η ∧ 0<M ∧ 0<K ∧
    ∀(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep),s.J=J→
      ActualOldOrdinarySpinAdmitted432 (s::tail)→1≤s.J-1→(∀a∈s::tail,a.L%2=1)→
      ∀(t:ℝ)(p:HistMomentum),p∈actualHistoryComplexBox432 (η/(s.L:ℝ)^2)→
      let C:=actualOldOrdinaryHistoryGramQuantitativeConstant432 J
      let lo:=((C*(s.L:ℝ))⁻¹)^2
      let Z:=actualOldOrdinaryHistoryCellGramLiteral432 s tail p-
        actualOldOrdinaryGramContourPoint432 lo M t•1
      IsUnit Z ∧ ‖Z⁻¹‖≤K*(s.L:ℝ)^2:=by
  obtain ⟨η,M,K,hη,hM,hK,hAlias⟩:=actualOldOrdinaryGramAliasContourUniform432 J
  refine ⟨η,M,Real.exp (8*η)*K,hη,hM,by positivity,?_⟩
  intro s tail hJ hAd hm hodd t p hp
  let L:=s.L
  let C:=actualOldOrdinaryHistoryGramQuantitativeConstant432 J
  let lo:=((C*(L:ℝ))⁻¹)^2
  let z:=actualOldOrdinaryGramContourPoint432 lo M t
  let G:=actualOldOrdinaryHistoryCellGramLiteral432 s tail p-z•1
  let A:=actualOldOrdinaryHistoryGramAlias432 s tail p-z•1
  let V:=actualOldOrdinaryCompressionDFT432 L p
  let Vi:=actualOldOrdinaryCompressionIDFT432 L p
  have hLo:=hodd s (List.mem_cons_self ..)
  have hI:Vi*V=1 ∧ V*Vi=1:=actualOldOrdinaryCompressionDFTInverse432 L s.hL p
  have hG:G*V=V*A:=by
    unfold G A
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,
      actualOldOrdinaryHistoryGramAliasIntertwine432 s tail hLo p]
  obtain ⟨hU,hInv⟩:=hAlias s tail hJ hAd hm hodd t p hp
  have hUA:IsUnit A.det:=(Matrix.isUnit_iff_isUnit_det _).mp hU
  obtain ⟨hDG,hVG⟩:=actualOldOrdinaryGramInverseIntertwine432 G A V Vi hG hI.2 hI.1 hUA
  have hGinv:G⁻¹=V*A⁻¹*Vi:=by
    calc
      _=G⁻¹*(V*Vi):=by rw [hI.2,mul_one]
      _=(G⁻¹*V)*Vi:=by rw [Matrix.mul_assoc]
      _=_:=by rw [hVG]
  have hL1:1≤(L:ℝ):=by exact_mod_cast (show 1≤L by have h:=s.hL;omega)
  have hIm(i:Fin 4):|(p i).im|≤η:=(hp i).2.le.trans (div_le_self hη.le (by nlinarith))
  obtain ⟨hV,hVi⟩:=actualOldOrdinaryGramCompressionComplexDFT432 L s.hL hLo p η hη.le hIm
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr hDG,?_⟩
  change ‖G⁻¹‖≤Real.exp (8*η)*K*(L:ℝ)^2
  rw [hGinv]
  calc
    _≤‖V*A⁻¹‖*‖Vi‖:=Matrix.l2_opNorm_mul _ _
    _≤(Real.exp (4*η)*(K*(L:ℝ)^2))*Real.exp (4*η):=mul_le_mul
      ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hV hInv (norm_nonneg _) (by positivity))) hVi (norm_nonneg _) (by positivity)
    _=_:=by rw [show 8*η=4*η+4*η by ring,Real.exp_add];ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramPhysicalContour432
