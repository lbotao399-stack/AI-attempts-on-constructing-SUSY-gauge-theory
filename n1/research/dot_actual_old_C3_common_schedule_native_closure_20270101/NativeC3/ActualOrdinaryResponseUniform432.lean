import ActualOrdinaryC3BudgetAssembly432
import ActualOldNativeMfAliasProductBound432
import ActualOldUniformModifiedInvBounds432

/-! Actual coarse response R=I+σ E H^-1 E^sharp, with uniform outgoing
old history and physical real momentum. Its entry and spectral
budget are fixed before L; no supplied arbitrary response fit. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix ComplexOrder

def actualOldC3ResponseEntryConst432 (J:ℕ)(κmin σ:ℝ):ℝ:=
  1+σ*36*actualOldHistUniformDEntry432^2*(actualOldHistUniformMetricLower432 J κmin)⁻¹

def actualOldC3ResponseRangeLower432 (J:ℕ)(κmin σ:ℝ):ℝ:=
  ((Fintype.card HistThree:ℝ)^2*(actualOldC3ResponseEntryConst432 J κmin σ)^2)⁻¹

theorem actualOldC3ResponseEntryBound432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin σ:ℝ)(hmin:0<κmin)(hσ:0≤σ)(hκ:∀s∈steps,κmin≤s.κ)
    (p:HistMomentum)(hp:∀i,(p i).im=0 ∧ |(p i).re|≤Real.pi)
    (i j:HistThree):
    ‖((1:Matrix HistThree HistThree ℂ)+(σ:ℂ) •
      (histDnext 2 p*(actualRegularHsymbol (actualOldDiagonalHistory432 steps) p)⁻¹*histDnextStar 2 p)) i j‖≤
      actualOldC3ResponseEntryConst432 J κmin σ:=by
  let D:=actualOldHistUniformDEntry432
  let H:ℝ:=(actualOldHistUniformMetricLower432 J κmin)⁻¹
  let E:=histDnext 2 p
  let Hi:Matrix HistTwo HistTwo ℂ:=(actualRegularHsymbol (actualOldDiagonalHistory432 steps) p)⁻¹
  have hD:0≤D:=by unfold D actualOldHistUniformDEntry432;positivity
  have hH:0≤H:=inv_nonneg.mpr (actualOldHistUniformMetricLowerPositive432 J κmin hmin).le
  have hpNum:ActualHistoryNumericalCube432 p:=fun a=>⟨(hp a).2.trans (by linarith),by simp [(hp a).1]⟩
  have hw:= (actualOldDiagonalHistoryUniformMetricAnalytic432 J steps hA hJ κmin hmin hκ).1
  have hpBox:p∈actualHistoryComplexBox432 (actualOldHistUniformHWidth432 J κmin):=
    fun a=>⟨(hp a).2.trans_lt (by linarith),by simpa [(hp a).1] using hw⟩
  have hE:∀a b,‖E a b‖≤D:=fun a b=>actualOldHistUniformDnextEntryUpper432 2 p hpNum a b
  have hI:∀a b,‖Hi a b‖≤H:=
    actualOldHistUniformRegularInvEntryUpper432 J steps hA hJ κmin hmin hκ p hpBox
  have hEt:∀a b,‖histDnextStar 2 p a b‖≤D:=by
    intro a b
    rw [actualHistDnextRealStar432 2 p (fun a=>(hp a).1),Matrix.conjTranspose_apply,norm_star]
    exact hE b a
  have hcard:Fintype.card HistTwo=6:=by decide
  have h1:∀a b,‖(E*Hi) a b‖≤6*D*H:=by
    intro a b
    simpa [hcard] using actualOldNativeMfMatMulEntryBound432 E Hi D H hD hH hE hI a b
  have h2:=actualOldNativeMfMatMulEntryBound432 (E*Hi) (histDnextStar 2 p)
    (6*D*H) D (by positivity) hD h1 hEt i j
  have h2':‖(E*Hi*histDnextStar 2 p) i j‖≤36*D^2*H:=by
    rw [hcard] at h2
    calc
      _≤(6:ℝ)*(6*D*H)*D:=by simpa using h2
      _=_:=by ring
  unfold actualOldC3ResponseEntryConst432
  change ‖((1:Matrix HistThree HistThree ℂ)+(σ:ℂ) • (E*Hi*histDnextStar 2 p)) i j‖≤1+σ*36*D^2*H
  rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  have ho:‖(1:Matrix HistThree HistThree ℂ) i j‖≤1:=by
    by_cases h:i=j <;> simp [Matrix.one_apply,h]
  calc
    _≤‖(1:Matrix HistThree HistThree ℂ) i j‖+‖(σ:ℂ)*(E*Hi*histDnextStar 2 p) i j‖:=norm_add_le _ _
    _≤1+σ*(36*D^2*H):=by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hσ]
      exact add_le_add ho (mul_le_mul_of_nonneg_left h2' hσ)
    _=_:=by ring

theorem actualOldC3ResponseConstPositive432 (J:ℕ)(κmin σ:ℝ)(hmin:0<κmin)(hσ:0≤σ):
    0<actualOldC3ResponseEntryConst432 J κmin σ:=by
  have h:=actualOldHistUniformMetricLowerPositive432 J κmin hmin
  unfold actualOldC3ResponseEntryConst432
  positivity

theorem actualOldC3ResponseRangeLowerPositive432 (J:ℕ)(κmin σ:ℝ)(hmin:0<κmin)(hσ:0≤σ):
    0<actualOldC3ResponseRangeLower432 J κmin σ:=by
  have h:=actualOldC3ResponseConstPositive432 J κmin σ hmin hσ
  have hc:Fintype.card HistThree=4:=by decide
  unfold actualOldC3ResponseRangeLower432
  rw [hc]
  positivity

theorem actualOldC3UniformResponsePSD432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin σ:ℝ)(hmin:0<κmin)(hσ:0≤σ)(hκ:∀s∈steps,κmin≤s.κ)
    (p:HistMomentum)(hp:∀i,(p i).im=0 ∧ |(p i).re|≤Real.pi):
    let R:Matrix HistThree HistThree ℂ:=1+(σ:ℂ) •
      (histDnext 2 p*(actualRegularHsymbol (actualOldDiagonalHistory432 steps) p)⁻¹*histDnextStar 2 p)
    ((1:Matrix HistThree HistThree ℂ)-(actualOldC3ResponseRangeLower432 J κmin σ:ℂ) • (Rᴴ*R)).PosSemidef:=by
  let R:Matrix HistThree HistThree ℂ:=1+(σ:ℂ) •
      (histDnext 2 p*(actualRegularHsymbol (actualOldDiagonalHistory432 steps) p)⁻¹*histDnextStar 2 p)
  let C:=actualOldC3ResponseEntryConst432 J κmin σ
  let m:=actualOldC3ResponseRangeLower432 J κmin σ
  have hc:0<C:=actualOldC3ResponseConstPositive432 J κmin σ hmin hσ
  have hm:0<m:=actualOldC3ResponseRangeLowerPositive432 J κmin σ hmin hσ
  have hR:∀i j,‖R i j‖≤C:=actualOldC3ResponseEntryBound432 J steps hA hJ κmin σ hmin hσ hκ p hp
  have hb:m*(Fintype.card HistThree:ℝ)^2*C^2≤1:=by
    have hc':Fintype.card HistThree=4:=by decide
    unfold m actualOldC3ResponseRangeLower432
    change ((Fintype.card HistThree:ℝ)^2*C^2)⁻¹*(Fintype.card HistThree:ℝ)^2*C^2≤1
    rw [mul_assoc,inv_mul_cancel₀]
    rw [hc'];positivity
  exact actualHistResponseBudgetPSD432 R C m hc.le hm.le hR hb

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldC3ResponseEntryBound432

#print axioms Step17Source.Occupied.HardTwo.actualOldC3UniformResponsePSD432
