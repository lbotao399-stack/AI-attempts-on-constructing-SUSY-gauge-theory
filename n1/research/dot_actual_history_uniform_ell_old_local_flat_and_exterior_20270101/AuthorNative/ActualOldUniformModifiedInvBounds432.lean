import ActualOldUniformMetric432
import ActualModifiedHistoryMetricRealPositive432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix ComplexOrder MatrixOrder
theorem actualOldDiagonalHistoryHPosDefReal432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀step∈steps,1<step.L)
    (hκ:∀step∈steps,0<step.κ)(p:HistMomentum)(hp:ActualHistoryRealCube432 p):
    (actualRegularHsymbol (actualOldDiagonalHistory432 steps) p).PosDef:=by
  unfold actualRegularHsymbol
  apply Matrix.PosDef.diagonal
  intro I
  obtain ⟨r,hr,he⟩:=actualOldDiagonalHistoryHentryPositive432 steps hL hκ p hp I
  rw [he]
  exact_mod_cast hr

theorem actualOldHistMatMulEntryBound432 {I R K:Type}[Fintype R]
    (A:Matrix I R ℂ)(B:Matrix R K ℂ)(a b:ℝ)(ha:0≤a)(hb:0≤b)
    (hA:∀i r,‖A i r‖≤a)(hB:∀r k,‖B r k‖≤b)(i:I)(k:K):
    ‖(A*B) i k‖≤(Fintype.card R:ℝ)*a*b:=by
  rw [Matrix.mul_apply]
  calc
    _≤∑r:R,‖A i r*B r k‖:=norm_sum_le _ _
    _≤∑r:R,a*b:=Finset.sum_le_sum (fun r _=>by
      rw [norm_mul]; exact mul_le_mul (hA i r) (hB r k) (norm_nonneg _) ha)
    _=_:=by simp [nsmul_eq_mul,mul_assoc]

theorem actualOldHistDiagonalInvExact432 {I:Type}[Fintype I][DecidableEq I]
    (f:I→ℂ)(hf:∀i,f i≠0):
    (Matrix.diagonal f)⁻¹=Matrix.diagonal (fun i=>(f i)⁻¹):=by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h:i=j
  · subst j; simp [hf i]
  · simp [Matrix.diagonal_apply,Matrix.one_apply,h]

theorem actualOldHistUniformMetricLowerPositive432 (J:ℕ)(κmin:ℝ)(hmin:0<κmin):
    0<actualOldHistUniformMetricLower432 J κmin:=by
  unfold actualOldHistUniformMetricLower432
  have hH:=actualOldHistUniformHScalarUpperPositive432 J κmin hmin
  have hG:=actualOldHistUniformGhatUpperPositive432 J κmin hmin
  positivity

theorem actualOldHistUniformMetricUpperPositive432 (J:ℕ)(κmin:ℝ)(hmin:0<κmin):
    0<actualOldHistUniformMetricUpper432 J κmin:=by
  unfold actualOldHistUniformMetricUpper432
  have hh:=actualOldHistUniformHRealLowerPositive432 J κmin hmin
  have hm:=actualHistUniformPrincipalmPositive432 J
  positivity

theorem actualOldHistUniformRegularInvEntryUpper432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (actualOldHistUniformHWidth432 J κmin))
    (i j:HistTwo):
    ‖(actualRegularHsymbol (actualOldDiagonalHistory432 steps) p)⁻¹ i j‖≤
      (actualOldHistUniformMetricLower432 J κmin)⁻¹:=by
  let f:=fun i:HistTwo=>actualRegularHentry (actualOldDiagonalHistory432 steps) p i
  have hP:=actualOldHistUniformMetricLowerPositive432 J κmin hmin
  have hF:∀i,actualOldHistUniformMetricLower432 J κmin≤‖f i‖:=
    fun i=>(actualOldDiagonalHistoryUniformMetricEntryBounds432 J steps hA hJ κmin hmin hκ p hp i).1
  have hn:∀i,f i≠0:=fun i=>norm_pos_iff.mp (hP.trans_le (hF i))
  change ‖(Matrix.diagonal f)⁻¹ i j‖≤_
  rw [actualOldHistDiagonalInvExact432 f hn]
  by_cases h:i=j
  · subst j
    rw [Matrix.diagonal_apply_eq,norm_inv]
    exact (inv_le_inv₀ (hP.trans_le (hF i)) hP).mpr (hF i)
  · simp [Matrix.diagonal_apply,h,inv_nonneg.mpr hP.le]

def actualOldHistUniformDEntry432:ℝ:=4*(Real.exp (1/100)+1)

theorem actualOldHistUniformDnextEntryUpper432 (r:ℕ)(p:HistMomentum)
    (hp:ActualHistoryNumericalCube432 p)(I:HistFace (r+1))(J:HistFace r):
    ‖histDnext r p I J‖≤actualOldHistUniformDEntry432:=by
  classical
  let Q:=Real.exp (1/100)+1
  have hcard:I.val.card≤4:=by
    simpa using Finset.card_le_univ I.val
  unfold histDnext
  calc
    _≤∑a∈I.val,‖if I.val.erase a=J.val then
      (-1:ℂ)^((I.val.filter (fun b=>b<a)).card)*histQ p a else 0‖:=norm_sum_le _ _
    _≤∑a∈I.val,Q:=by
      apply Finset.sum_le_sum
      intro a _
      split
      · simpa [Q,norm_mul,norm_pow] using actualHistQUpper432 p a (1/100) (hp a).2
      · simp [Q]; positivity
    _≤_:=by
      rw [Finset.sum_const,nsmul_eq_mul]
      change (I.val.card:ℝ)*Q≤4*Q
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

def actualOldHistUniformModifiedInvEntryConst432 (J:ℕ)(κmin σ:ℝ):ℝ:=
  let B:ℝ:=(actualOldHistUniformMetricLower432 J κmin)⁻¹
  B+σ*(Fintype.card HistTwo:ℝ)^2*(Fintype.card HistThree:ℝ)*
    B^2*actualOldHistUniformDEntry432^2

def actualOldHistUniformModifiedInvLower432 (J:ℕ)(κmin:ℝ):ℝ:=
  (actualOldHistUniformMetricUpper432 J κmin)⁻¹

theorem actualOldDiagonalHistoryUniformModifiedInvEntryUpper432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(σ:ℝ)(hσ:0≤σ)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (actualOldHistUniformHWidth432 J κmin))
    (i j:HistTwo):
    ‖actualModifiedHinv (actualOldDiagonalHistory432 steps) σ p i j‖≤
      actualOldHistUniformModifiedInvEntryConst432 J κmin σ:=by
  let Hi:Matrix HistTwo HistTwo ℂ:=(actualRegularHsymbol (actualOldDiagonalHistory432 steps) p)⁻¹
  let D:=histDnext 2 p
  let Ds:=histDnextStar 2 p
  let B:ℝ:=(actualOldHistUniformMetricLower432 J κmin)⁻¹
  let c:=actualOldHistUniformDEntry432
  have hB:0≤B:=inv_nonneg.mpr (actualOldHistUniformMetricLowerPositive432 J κmin hmin).le
  have hc:0≤c:=by unfold c actualOldHistUniformDEntry432; positivity
  have hHi:∀i j,‖Hi i j‖≤B:=actualOldHistUniformRegularInvEntryUpper432 J steps hA hJ κmin hmin hκ p hp
  obtain ⟨hw,hw',hH⟩:=actualOldDiagonalHistoryUniformHscalarNonzero432 J steps hA hJ κmin hmin hκ
  obtain ⟨hv,hv',hP⟩:=actualOldDiagonalHistoryUniformPrincipalNonzero432 J steps hA hJ κmin hmin hκ
  have hBox:ActualHistoryNumericalCube432 p:=by
    apply actualHistoryUniformOpenInside432
    rw [←actualHistoryUniformBoxEq432]
    intro i; exact ⟨(hp i).1.trans_le (by linarith),(hp i).2.trans_le (by linarith)⟩
  have hD:∀i j,‖D i j‖≤c:=fun i j=>actualOldHistUniformDnextEntryUpper432 2 p hBox i j
  have hDs:∀i j,‖Ds i j‖≤c:=fun i j=>
    actualOldHistUniformDnextEntryUpper432 2 (-p) (actualHistNumericalCubeNeg432 p hBox) j i
  have h1:∀i j,‖(Hi*Ds) i j‖≤(Fintype.card HistTwo:ℝ)*B*c:=
    fun i j=>actualOldHistMatMulEntryBound432 Hi Ds B c hB hc hHi hDs i j
  have h2:∀i j,‖(Hi*Ds*D) i j‖≤
      (Fintype.card HistThree:ℝ)*((Fintype.card HistTwo:ℝ)*B*c)*c:=
    fun i j=>actualOldHistMatMulEntryBound432 (Hi*Ds) D _ c (by positivity) hc h1 hD i j
  have h3:=actualOldHistMatMulEntryBound432 (Hi*Ds*D) Hi _ B (by positivity) hB h2 hHi i j
  change ‖Hi i j+(σ:ℂ)*(Hi*Ds*D*Hi) i j‖≤_
  calc
    _≤‖Hi i j‖+‖(σ:ℂ)*(Hi*Ds*D*Hi) i j‖:=norm_add_le _ _
    _≤_:=by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hσ]
      unfold actualOldHistUniformModifiedInvEntryConst432
      exact (add_le_add (hHi i j) (mul_le_mul_of_nonneg_left h3 hσ)).trans_eq (by ring)

theorem actualOldDiagonalHistoryUniformModifiedInvShiftPSD432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(σ:ℝ)(hσ:0≤σ)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (actualOldHistUniformHWidth432 J κmin))
    (hr:∀i,(p i).im=0):
    (actualModifiedHinv (actualOldDiagonalHistory432 steps) σ p-
      (actualOldHistUniformModifiedInvLower432 J κmin:ℂ) • (1:Matrix HistTwo HistTwo ℂ)).PosSemidef:=by
  let S:=actualOldDiagonalHistory432 steps
  let f:=fun I:HistTwo=>actualRegularHentry S p I
  let Hi:Matrix HistTwo HistTwo ℂ:=(actualRegularHsymbol S p)⁻¹
  let D:=histDnext 2 p
  let lo:=actualOldHistUniformModifiedInvLower432 J κmin
  have hL:∀s∈steps,1<s.L:=fun s hs=>by have h:=(actualHistAdmissionWidths432 J steps hA s hs).2.1; omega
  have hκ0:∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
  obtain ⟨hw,hw',hH⟩:=actualOldDiagonalHistoryUniformHscalarNonzero432 J steps hA hJ κmin hmin hκ
  obtain ⟨hv,hv',hP⟩:=actualOldDiagonalHistoryUniformPrincipalNonzero432 J steps hA hJ κmin hmin hκ
  have hCube:ActualHistoryRealCube432 p:=by
    intro i; exact ⟨hr i,(hp i).1.trans (by linarith [Real.pi_gt_three])⟩
  have hHi:Hi.PosDef:=(actualOldDiagonalHistoryHPosDefReal432 steps hL hκ0 p hCube).inv
  have hF:=fun I=>actualOldDiagonalHistoryHentryPositive432 steps hL hκ0 p hCube I
  have hn:∀I,f I≠0:=fun I=>actualHistPosNonzero432 (hF I)
  have hEq:Hi=Matrix.diagonal (fun I=>(f I)⁻¹):=actualOldHistDiagonalInvExact432 f hn
  have hLow:(Hi-(lo:ℂ) • (1:Matrix HistTwo HistTwo ℂ)).PosSemidef:=by
    rw [hEq,show (lo:ℂ) • (1:Matrix HistTwo HistTwo ℂ)=Matrix.diagonal (fun _=>(lo:ℂ)) by
      ext i j; by_cases h:i=j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,h]]
    rw [show Matrix.diagonal (fun I=>(f I)⁻¹) - Matrix.diagonal (fun _ : HistTwo =>(lo:ℂ)) = Matrix.diagonal (fun I=>(f I)⁻¹-(lo:ℂ)) by
      ext i j; by_cases h:i=j <;> simp [Matrix.diagonal_apply,h]]
    apply Matrix.PosSemidef.diagonal
    intro I
    obtain ⟨x,hx,hxe⟩:=hF I
    have hU:= (actualOldDiagonalHistoryUniformMetricEntryBounds432 J steps hA hJ κmin hmin hκ p hp I).2
    change f I=(x:ℂ) at hxe
    change ‖f I‖≤_ at hU
    rw [hxe,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx] at hU
    have hUpper:=actualOldHistUniformMetricUpperPositive432 J κmin hmin
    have hInv:lo≤x⁻¹:=(inv_le_inv₀ hUpper hx).mpr hU
    change (0:ℂ)≤(f I)⁻¹-(lo:ℂ)
    rw [hxe,←Complex.ofReal_inv,←Complex.ofReal_sub]
    exact_mod_cast sub_nonneg.mpr hInv
  have hD:(D*Hi)ᴴ*(D*Hi)=Hi*histDnextStar 2 p*D*Hi:=by
    rw [Matrix.conjTranspose_mul,hHi.1,←actualHistDnextRealStar432 2 p hr]
    simp [Matrix.mul_assoc,D]
  have hPSD:(Hi*histDnextStar 2 p*D*Hi).PosSemidef:=by
    rw [←hD]
    exact Matrix.posSemidef_conjTranspose_mul_self (D*Hi)
  change (Hi+(σ:ℂ) • (Hi*histDnextStar 2 p*D*Hi)-(lo:ℂ) • 1).PosSemidef
  rw [show Hi+(σ:ℂ) • (Hi*histDnextStar 2 p*D*Hi)-(lo:ℂ) •
      (1:Matrix HistTwo HistTwo ℂ)=
    (Hi-(lo:ℂ) • 1)+(σ:ℂ) • (Hi*histDnextStar 2 p*D*Hi) by abel]
  exact hLow.add (hPSD.smul (by exact_mod_cast hσ : (0:ℂ)≤(σ:ℂ)))


end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldDiagonalHistoryUniformModifiedInvShiftPSD432
#print axioms Step17Source.Occupied.HardTwo.actualOldDiagonalHistoryUniformModifiedInvEntryUpper432
