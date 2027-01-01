import ActualOrdinaryBareUniformMetric432
import ActualHistoryUniformModifiedInvBounds432

/-! Literal ordinary-only modified inverse H: true bare positive
diagonal H, actual d2 complement and uniform entry/PSD bound. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix ComplexOrder MatrixOrder

theorem actualOrdinaryBareHPosDefReal432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀step∈steps,1<step.L)
    (hκ:∀step∈steps,0<step.κ)(p:HistMomentum)(hp:ActualHistoryRealCube432 p):
    (actualRegularHsymbol (actualOrdinaryBareDiagonalHistory432 steps) p).PosDef:=by
  unfold actualRegularHsymbol
  apply Matrix.PosDef.diagonal
  intro I
  obtain ⟨r,hr,he⟩:=actualOrdinaryBareHentryPositive432 steps hL hκ p hp I
  rw [he]
  exact_mod_cast hr

theorem actualBareModifiedHistoryHinvPosDefReal432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀step∈steps,1<step.L)
    (hκ:∀step∈steps,0<step.κ)(σ:ℝ)(hσ:0≤σ)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p):
    (actualModifiedHinv (actualOrdinaryBareDiagonalHistory432 steps) σ p).PosDef:=by
  let Hi:Matrix HistTwo HistTwo ℂ:=(actualRegularHsymbol (actualOrdinaryBareDiagonalHistory432 steps) p)⁻¹
  let D:=histDnext 2 p
  have hHi:Hi.PosDef:=(actualOrdinaryBareHPosDefReal432 steps hL hκ p hp).inv
  have hD:(D*Hi)ᴴ*(D*Hi)=(Hi*histDnextStar 2 p*D*Hi):=by
    rw [Matrix.conjTranspose_mul,hHi.1,
      ←actualHistDnextRealStar432 2 p (fun i=>(hp i).1)]
    simp [Matrix.mul_assoc,D]
  have hPSD:(Hi*histDnextStar 2 p*D*Hi).PosSemidef:=by
    rw [←hD]
    exact Matrix.posSemidef_conjTranspose_mul_self (D*Hi)
  exact hHi.add_posSemidef (hPSD.smul (by exact_mod_cast hσ : (0:ℂ)≤(σ:ℂ)))

theorem actualBareModifiedHistoryHPosDefReal432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀step∈steps,1<step.L)
    (hκ:∀step∈steps,0<step.κ)(σ:ℝ)(hσ:0≤σ)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p):
    (actualModifiedH (actualOrdinaryBareDiagonalHistory432 steps) σ p).PosDef:=
  (actualBareModifiedHistoryHinvPosDefReal432 steps hL hκ σ hσ p hp).inv

theorem actualBareUniformMetricLowerPositive432 (J:ℕ)(κmin:ℝ)(hmin:0<κmin):
    0<actualBareUniformMetricLower432 J κmin:=by
  unfold actualBareUniformMetricLower432
  have hH:=actualBareUniformHScalarUpperPositive432 J κmin hmin
  have hG:=actualBareUniformGhatUpperPositive432 J κmin hmin
  positivity

theorem actualBareUniformMetricUpperPositive432 (J:ℕ)(κmin:ℝ)(hmin:0<κmin):
    0<actualBareUniformMetricUpper432 J κmin:=by
  unfold actualBareUniformMetricUpper432
  have hh:=actualBareUniformHRealLowerPositive432 J κmin hmin
  have hm:=actualHistUniformPrincipalmPositive432 J
  positivity

theorem actualBareUniformRegularInvEntryUpper432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (actualBareUniformHWidth432 J κmin))
    (i j:HistTwo):
    ‖(actualRegularHsymbol (actualOrdinaryBareDiagonalHistory432 steps) p)⁻¹ i j‖≤
      (actualBareUniformMetricLower432 J κmin)⁻¹:=by
  let f:=fun i:HistTwo=>actualRegularHentry (actualOrdinaryBareDiagonalHistory432 steps) p i
  have hP:=actualBareUniformMetricLowerPositive432 J κmin hmin
  have hF:∀i,actualBareUniformMetricLower432 J κmin≤‖f i‖:=
    fun i=>(actualOrdinaryBareUniformMetricEntryBounds432 J steps hA hJ κmin hmin hκ p hp i).1
  have hn:∀i,f i≠0:=fun i=>norm_pos_iff.mp (hP.trans_le (hF i))
  change ‖(Matrix.diagonal f)⁻¹ i j‖≤_
  rw [actualHistDiagonalInvExact432 f hn]
  by_cases h:i=j
  · subst j
    rw [Matrix.diagonal_apply_eq,norm_inv]
    exact (inv_le_inv₀ (hP.trans_le (hF i)) hP).mpr (hF i)
  · simp [Matrix.diagonal_apply,h,inv_nonneg.mpr hP.le]

def actualBareUniformModifiedInvEntryConst432 (J:ℕ)(κmin σ:ℝ):ℝ:=
  let B:ℝ:=(actualBareUniformMetricLower432 J κmin)⁻¹
  B+σ*(Fintype.card HistTwo:ℝ)^2*(Fintype.card HistThree:ℝ)*
    B^2*actualHistUniformDEntry432^2

def actualBareUniformModifiedInvLower432 (J:ℕ)(κmin:ℝ):ℝ:=
  (actualBareUniformMetricUpper432 J κmin)⁻¹

theorem actualOrdinaryBareUniformModifiedInvEntryUpper432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(σ:ℝ)(hσ:0≤σ)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (actualBareUniformHWidth432 J κmin))
    (i j:HistTwo):
    ‖actualModifiedHinv (actualOrdinaryBareDiagonalHistory432 steps) σ p i j‖≤
      actualBareUniformModifiedInvEntryConst432 J κmin σ:=by
  let Hi:Matrix HistTwo HistTwo ℂ:=(actualRegularHsymbol (actualOrdinaryBareDiagonalHistory432 steps) p)⁻¹
  let D:=histDnext 2 p
  let Ds:=histDnextStar 2 p
  let B:ℝ:=(actualBareUniformMetricLower432 J κmin)⁻¹
  let c:=actualHistUniformDEntry432
  have hB:0≤B:=inv_nonneg.mpr (actualBareUniformMetricLowerPositive432 J κmin hmin).le
  have hc:0≤c:=by unfold c actualHistUniformDEntry432; positivity
  have hHi:∀i j,‖Hi i j‖≤B:=actualBareUniformRegularInvEntryUpper432 J steps hA hJ κmin hmin hκ p hp
  obtain ⟨hw,hw',hH⟩:=actualOrdinaryBareUniformHscalarNonzero432 J steps hA hJ κmin hmin hκ
  obtain ⟨hv,hv',hP⟩:=actualOrdinaryBareUniformPrincipalNonzero432 J steps hA hJ κmin hmin hκ
  have hBox:ActualHistoryNumericalCube432 p:=by
    apply actualHistoryUniformOpenInside432
    rw [←actualHistoryUniformBoxEq432]
    intro i; exact ⟨(hp i).1.trans_le (by linarith),(hp i).2.trans_le (by linarith)⟩
  have hD:∀i j,‖D i j‖≤c:=fun i j=>actualHistUniformDnextEntryUpper432 2 p hBox i j
  have hDs:∀i j,‖Ds i j‖≤c:=fun i j=>
    actualHistUniformDnextEntryUpper432 2 (-p) (actualHistNumericalCubeNeg432 p hBox) j i
  have h1:∀i j,‖(Hi*Ds) i j‖≤(Fintype.card HistTwo:ℝ)*B*c:=
    fun i j=>actualHistMatMulEntryBound432 Hi Ds B c hB hc hHi hDs i j
  have h2:∀i j,‖(Hi*Ds*D) i j‖≤
      (Fintype.card HistThree:ℝ)*((Fintype.card HistTwo:ℝ)*B*c)*c:=
    fun i j=>actualHistMatMulEntryBound432 (Hi*Ds) D _ c (by positivity) hc h1 hD i j
  have h3:=actualHistMatMulEntryBound432 (Hi*Ds*D) Hi _ B (by positivity) hB h2 hHi i j
  change ‖Hi i j+(σ:ℂ)*(Hi*Ds*D*Hi) i j‖≤_
  calc
    _≤‖Hi i j‖+‖(σ:ℂ)*(Hi*Ds*D*Hi) i j‖:=norm_add_le _ _
    _≤_:=by
      rw [norm_mul,Complex.norm_real,abs_of_nonneg hσ]
      unfold actualBareUniformModifiedInvEntryConst432
      exact (add_le_add (hHi i j) (mul_le_mul_of_nonneg_left h3 hσ)).trans_eq (by ring)

theorem actualOrdinaryBareUniformModifiedInvShiftPSD432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(σ:ℝ)(hσ:0≤σ)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (actualBareUniformHWidth432 J κmin))
    (hr:∀i,(p i).im=0):
    (actualModifiedHinv (actualOrdinaryBareDiagonalHistory432 steps) σ p-
      (actualBareUniformModifiedInvLower432 J κmin:ℂ) • (1:Matrix HistTwo HistTwo ℂ)).PosSemidef:=by
  let S:=actualOrdinaryBareDiagonalHistory432 steps
  let f:=fun I:HistTwo=>actualRegularHentry S p I
  let Hi:Matrix HistTwo HistTwo ℂ:=(actualRegularHsymbol S p)⁻¹
  let D:=histDnext 2 p
  let lo:=actualBareUniformModifiedInvLower432 J κmin
  have hL:∀s∈steps,1<s.L:=fun s hs=>by have h:=(actualHistAdmissionWidths432 J steps hA s hs).2.1; omega
  have hκ0:∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
  obtain ⟨hw,hw',hH⟩:=actualOrdinaryBareUniformHscalarNonzero432 J steps hA hJ κmin hmin hκ
  obtain ⟨hv,hv',hP⟩:=actualOrdinaryBareUniformPrincipalNonzero432 J steps hA hJ κmin hmin hκ
  have hCube:ActualHistoryRealCube432 p:=by
    intro i; exact ⟨hr i,(hp i).1.trans (by linarith [Real.pi_gt_three])⟩
  have hHi:Hi.PosDef:=(actualOrdinaryBareHPosDefReal432 steps hL hκ0 p hCube).inv
  have hF:=fun I=>actualOrdinaryBareHentryPositive432 steps hL hκ0 p hCube I
  have hn:∀I,f I≠0:=fun I=>actualHistPosNonzero432 (hF I)
  have hEq:Hi=Matrix.diagonal (fun I=>(f I)⁻¹):=actualHistDiagonalInvExact432 f hn
  have hLow:(Hi-(lo:ℂ) • (1:Matrix HistTwo HistTwo ℂ)).PosSemidef:=by
    rw [hEq,show (lo:ℂ) • (1:Matrix HistTwo HistTwo ℂ)=Matrix.diagonal (fun _=>(lo:ℂ)) by
      ext i j; by_cases h:i=j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,h]]
    rw [←Matrix.diagonal_sub]
    apply Matrix.PosSemidef.diagonal
    intro I
    obtain ⟨x,hx,hxe⟩:=hF I
    have hU:= (actualOrdinaryBareUniformMetricEntryBounds432 J steps hA hJ κmin hmin hκ p hp I).2
    change ‖f I‖≤_ at hU
    rw [hxe,Complex.norm_real,abs_of_pos hx] at hU
    have hUpper:=actualBareUniformMetricUpperPositive432 J κmin hmin
    have hInv:lo≤x⁻¹:=(inv_le_inv₀ hUpper hx).mpr hU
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
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryBareUniformModifiedInvShiftPSD432
