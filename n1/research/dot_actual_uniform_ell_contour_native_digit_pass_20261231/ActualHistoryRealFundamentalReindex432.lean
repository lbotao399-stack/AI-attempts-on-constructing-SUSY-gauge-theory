import ActualHistoryUniformMetric432
import ActualModifiedHistoryMetricLocalSeam432

/-! Extend actual uniform real H/Hmod bounds to the enlarged
real cube by true coordinate seam transfers. Only actual
real covariance/metric periodicity is used, never principal
split periodicity. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

def actualHistRealCentered432 (z:ℂ):ℂ:=
  if Real.pi<z.re then z-(2*Real.pi:ℂ)
  else if z.re< -Real.pi then z+(2*Real.pi:ℂ) else z

def actualHistoryPartialRealCenter432 (S:Finset (Fin 4))(p:HistMomentum):HistMomentum:=
  fun i=>if i∈S then actualHistRealCentered432 (p i) else p i

def actualHistoryRealCenter432 (p:HistMomentum):HistMomentum:=
  actualHistoryPartialRealCenter432 Finset.univ p

theorem actualHistRealCenteredRe432 (z:ℂ)(hz:|z.re|≤3*Real.pi/2):
    |(actualHistRealCentered432 z).re|≤Real.pi:=by
  unfold actualHistRealCentered432
  split_ifs with h₁ h₂
  · simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofNat_re,
      Complex.ofNat_im,Complex.ofReal_im,zero_mul,sub_zero]
    exact abs_le.mpr ⟨by linarith [h₁],by linarith [(abs_le.mp hz).2,Real.pi_pos]⟩
  · simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofNat_re,
      Complex.ofNat_im,Complex.ofReal_im,zero_mul,sub_zero]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hz).1,Real.pi_pos],by linarith [h₂]⟩
  · exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem actualHistRealCenteredIm432 (z:ℂ):
    (actualHistRealCentered432 z).im=z.im:=by
  unfold actualHistRealCentered432
  split_ifs <;> simp [Complex.mul_im]

theorem actualHistoryPartialRealCenterRealCube432 (S:Finset (Fin 4))(p:HistMomentum)
    (hr:∀i,(p i).im=0)(hx:∀i,|(p i).re|≤3*Real.pi/2):
    ActualHistoryRealCube432 (actualHistoryPartialRealCenter432 S p):=by
  intro i
  by_cases hi:i∈S
  · simp only [actualHistoryPartialRealCenter432,hi,if_true,actualHistRealCenteredIm432,hr i]
    exact ⟨rfl,(actualHistRealCenteredRe432 (p i) (hx i)).trans_lt (by linarith [Real.pi_pos])⟩
  · simp only [actualHistoryPartialRealCenter432,hi,if_false,hr i]
    exact ⟨rfl,(hx i).trans_lt (by linarith [Real.pi_pos])⟩

theorem actualHistoryRealCenterFundamental432 (p:HistMomentum)
    (hr:∀i,(p i).im=0)(hx:∀i,|(p i).re|≤3*Real.pi/2):
    (∀i,(actualHistoryRealCenter432 p i).im=0)∧
      ∀i,|(actualHistoryRealCenter432 p i).re|≤Real.pi:=by
  constructor
  · intro i; simp [actualHistoryRealCenter432,actualHistoryPartialRealCenter432,actualHistRealCenteredIm432,hr i]
  · intro i; simpa [actualHistoryRealCenter432,actualHistoryPartialRealCenter432] using actualHistRealCenteredRe432 (p i) (hx i)

theorem actualHistoryPartialCenterHSeam432 (steps:List ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hκ:∀s∈steps,0<s.κ)
    (S:Finset (Fin 4))(p:HistMomentum)(hr:∀i,(p i).im=0)(hx:∀i,|(p i).re|≤3*Real.pi/2):
    actualRegularHsymbol (actualDiagonalHistory steps) (actualHistoryPartialRealCenter432 S p)=
      actualRegularHsymbol (actualDiagonalHistory steps) p:=by
  classical
  induction S using Finset.induction_on with
  | empty=>rfl
  | @insert i S hi ih=>
    let q:=actualHistoryPartialRealCenter432 S p
    let q':=actualHistoryPartialRealCenter432 (insert i S) p
    have hq:=actualHistoryPartialRealCenterRealCube432 S p hr hx
    have hq':=actualHistoryPartialRealCenterRealCube432 (insert i S) p hr hx
    change actualRegularHsymbol (actualDiagonalHistory steps) q' = _
    apply Eq.trans _ ih
    by_cases h:Real.pi<(p i).re
    · have he:actualHistoryMomentumTranslate432 q' (Pi.single i 1)=q:=by
        funext j
        by_cases hj:j=i
        · subst j
          simp [q,q',actualHistoryPartialRealCenter432,actualHistRealCentered432,h,hi,
            actualHistoryMomentumTranslate432,Pi.single_apply]
        · simp [q,q',actualHistoryPartialRealCenter432,hj,actualHistoryMomentumTranslate432,Pi.single_apply]
      have hh:=actualDiagonalHistoryRealMetricSeam432 steps hL hκ q' i hq' (he.symm ▸ hq)
      rw [he] at hh
      exact hh.symm
    · by_cases h':(p i).re< -Real.pi
      · have he:actualHistoryMomentumTranslate432 q (Pi.single i 1)=q':=by
          funext j
          by_cases hj:j=i
          · subst j
            simp [q,q',actualHistoryPartialRealCenter432,actualHistRealCentered432,h,h',hi,
              actualHistoryMomentumTranslate432,Pi.single_apply]
          · simp [q,q',actualHistoryPartialRealCenter432,hj,actualHistoryMomentumTranslate432,Pi.single_apply]
        have hh:=actualDiagonalHistoryRealMetricSeam432 steps hL hκ q i hq (he.symm ▸ hq')
        rw [he] at hh
        exact hh
      · have he:q'=q:=by
          funext j
          by_cases hj:j=i
          · subst j; simp [q,q',actualHistoryPartialRealCenter432,actualHistRealCentered432,h,h',hi]
          · simp [q,q',actualHistoryPartialRealCenter432,hj]
        rw [he]

theorem actualHistoryRealCenterH432 (steps:List ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hκ:∀s∈steps,0<s.κ)
    (p:HistMomentum)(hr:∀i,(p i).im=0)(hx:∀i,|(p i).re|≤3*Real.pi/2):
    actualRegularHsymbol (actualDiagonalHistory steps) (actualHistoryRealCenter432 p)=
      actualRegularHsymbol (actualDiagonalHistory steps) p:=
  actualHistoryPartialCenterHSeam432 steps hL hκ Finset.univ p hr hx

def actualHistoryRealCenterOffset432 (p:HistMomentum):ActualHistoryIntShift432:=
  fun i=>if Real.pi<(p i).re then -1 else if (p i).re< -Real.pi then 1 else 0

theorem actualHistoryRealCenterTranslate432 (p:HistMomentum):
    actualHistoryRealCenter432 p=
      actualHistoryMomentumTranslate432 p (actualHistoryRealCenterOffset432 p):=by
  funext i
  simp only [actualHistoryRealCenter432,actualHistoryPartialRealCenter432,
    Finset.mem_univ,if_true,actualHistRealCentered432,actualHistoryMomentumTranslate432,
    actualHistoryRealCenterOffset432]
  split_ifs <;> norm_num <;> ring

theorem actualHistoryRealCenterModifiedH432 (steps:List ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hκ:∀s∈steps,0<s.κ)(σ:ℝ)
    (p:HistMomentum)(hr:∀i,(p i).im=0)(hx:∀i,|(p i).re|≤3*Real.pi/2):
    actualModifiedH (actualDiagonalHistory steps) σ (actualHistoryRealCenter432 p)=
      actualModifiedH (actualDiagonalHistory steps) σ p:=by
  unfold actualModifiedH actualModifiedHinv
  rw [actualHistoryRealCenterH432 steps hL hκ p hr hx,
    actualHistoryRealCenterTranslate432 p,actualHistDnextPeriod432,actualHistDnextStarPeriod432]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistoryRealCenterH432
#print axioms Step17Source.Occupied.HardTwo.actualHistoryRealCenterModifiedH432
