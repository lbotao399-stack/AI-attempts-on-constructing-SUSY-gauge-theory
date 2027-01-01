import ActualOrdinaryEllContourFactor432
import Mathlib.MeasureTheory.Function.LocallyIntegrable

noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Set Complex MeasureTheory
open scoped BigOperators Interval Topology

/-- Actual fixed positive-width ordinary momentum tube, not
a finite mesh or alternate covariance chart. -/
def actualEllPhysicalTube432 (w:ℝ):Set HistMomentum:=
  {p|∀i:Fin 4,|Complex.re (p i)|<Real.pi+w ∧ |Complex.im (p i)|<w}

/-- True physical analytic receipt for the original actual
positive contour ell symbol, with actual inherited history and
same row normalization. The remaining upstream contour source
must establish this literal receipt. -/
def ActualEllPhysicalTubeAnalytic432 (gaugeHs:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(w C:ℝ):Prop:=
  (∀a b:HistTwo,DifferentiableOn ℂ
      (fun p=>actualEllSymbol (actualDiagonalHistory gaugeHs) row.σfine row.cdfine
        row.fineRoot p a b) (actualEllPhysicalTube432 w)) ∧
    (∀p∈actualEllPhysicalTube432 w,∀a b:HistTwo,
      ‖actualEllSymbol (actualDiagonalHistory gaugeHs) row.σfine row.cdfine
        row.fineRoot p a b‖≤C)

theorem actualEllHeightAbs432 (η:ℝ)(hη:0≤η)(z:LiftVector)(i:Fin 4):
    |actualEllFourierHeight432 η z i|≤η:=by
  unfold actualEllFourierHeight432
  by_cases hn:z i<0 <;> by_cases hz:z i=0 <;> simp [hn,hz,abs_neg,abs_of_nonneg hη,hη]

theorem actualEllPartialPointTube432 (η w:ℝ)(hη:0≤η)(hw:η<w)
    (z:LiftVector)(S:Finset (Fin 4))(p:Momentum)(hp:p∈physicalMomentumBox):
    actualEllPartialPoint432 η z S p∈actualEllPhysicalTube432 w:=by
  intro i
  constructor
  · have hx:|p i|≤Real.pi:=abs_le.mpr (hp i)
    unfold actualEllPartialPoint432
    by_cases hi:i∈S <;> simpa [hi,Complex.mul_re] using hx.trans_lt (by linarith : Real.pi<Real.pi+w)
  · unfold actualEllPartialPoint432
    by_cases hi:i∈S
    · simpa [hi,Complex.mul_im] using
        (actualEllHeightAbs432 η hη z i).trans_lt hw
    · simpa [hi] using hη.trans_lt hw

theorem actualEllSlicePointTube432 (η w:ℝ)(hη:0≤η)(hw:η<w)
    (z:LiftVector)(S:Finset (Fin 4))(i:Fin 4)(y:Fin 3→ℝ)(hy:y∈actualFourierRestBox432)
    (t:ℂ)(ht:t∈uIcc (-Real.pi) Real.pi ×ℂ
      uIcc 0 (actualEllFourierHeight432 η z i)):
    Function.update (actualEllPartialPoint432 η z S (i.insertNth 0 y)) i t∈
      actualEllPhysicalTube432 w:=by
  intro j
  by_cases hj:j=i
  · subst j
    simp only [Function.update_self]
    constructor
    · have hRe:=ht.1
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hRe
      exact (abs_le.mpr hRe).trans_lt (by linarith)
    · have hv:|actualEllFourierHeight432 η z i|≤η:=actualEllHeightAbs432 η hη z i
      have hm:=ht.2
      have hl:-η≤t.im:=by
        apply le_trans _ hm.1
        exact le_min (by linarith) ((abs_le.mp hv).1)
      have hu:t.im≤η:=by
        apply le_trans hm.2
        exact max_le hη ((abs_le.mp hv).2)
      exact (abs_le.mpr ⟨hl,hu⟩).trans_lt hw
  · rw [Function.update_of_ne hj]
    have hp:i.insertNth 0 y∈physicalMomentumBox:=by
      intro k
      by_cases hk:k=i
      · subst k
        simpa [Fin.insertNth_apply_same] using (show -Real.pi≤(0:ℝ) ∧ 0≤Real.pi from ⟨by linarith [Real.pi_pos],Real.pi_pos.le⟩)
      · obtain ⟨r,rfl⟩:=Fin.exists_succAbove_eq hk
        simpa [Fin.insertNth_apply_succAbove] using (show -Real.pi≤y r ∧ y r≤Real.pi from ⟨hy.1 r,hy.2 r⟩)
    exact actualEllPartialPointTube432 η w hη hw z S (i.insertNth 0 y) hp j

/-- Actual entire Fourier phase times the literal positive ell
symbol on its true analytic tube. -/
theorem actualEllComplexFourierDifferentiableOn432
    (gaugeHs:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (w C:ℝ)(hA:ActualEllPhysicalTubeAnalytic432 gaugeHs row w C)
    (z:LiftVector)(a b:HistTwo):
    DifferentiableOn ℂ (actualEllComplexFourier432 gaugeHs row z a b)
      (actualEllPhysicalTube432 w):=by
  have hdot:Differentiable ℂ (fun p:HistMomentum=>actualEllComplexDot432 p z):=by
    unfold actualEllComplexDot432
    apply Differentiable.fun_sum
    intro i _
    exact (differentiable_apply i).mul_const _
  unfold actualEllComplexFourier432
  exact (Complex.differentiable_exp.comp (hdot.const_mul _)).differentiableOn.mul (hA.1 a b)

/-- Direct complex slice differentiability on the ACTUAL
signed contour rectangle, from original true analytic tube. -/
theorem actualEllPhysicalSlicesFromTube432
    (gaugeHs:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (η w C:ℝ)(hη:0≤η)(hw:η<w)
    (hA:ActualEllPhysicalTubeAnalytic432 gaugeHs row w C):
    ActualEllPhysicalSliceAnalytic432 gaugeHs row η:=by
  intro z a b S i hi y hy
  let base:=actualEllPartialPoint432 η z S (i.insertNth 0 y)
  have hd:Differentiable ℂ (fun t:ℂ=>Function.update base i t):=by
    apply differentiable_pi.mpr
    intro j
    by_cases h:j=i
    · subst j
      simpa using (differentiable_id : Differentiable ℂ (fun t:ℂ=>t))
    · simpa [Function.update_of_ne h] using
        (differentiable_const (c:=base j) : Differentiable ℂ (fun _ : ℂ=>base j))
  exact (actualEllComplexFourierDifferentiableOn432 gaugeHs row w C hA z a b).comp
    hd.differentiableOn
    (fun t ht=>actualEllSlicePointTube432 η w hη hw z S i y hy t ht)

/-- Actual partial shift to complex momentum is a real
continuous map; true analytic integrand on compact physical box
therefore integrable (no arbitrary selected source density). -/
theorem actualEllPartialIntegrableFromTube432
    (gaugeHs:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (η w C:ℝ)(hη:0≤η)(hw:η<w)
    (hA:ActualEllPhysicalTubeAnalytic432 gaugeHs row w C)
    (z:LiftVector)(a b:HistTwo)(S:Finset (Fin 4)):
    IntegrableOn (actualEllPartialIntegrand432 gaugeHs row η z a b S)
      physicalMomentumBox:=by
  have hc:Continuous (actualEllPartialPoint432 η z S):=by
    apply continuous_pi
    intro i
    unfold actualEllPartialPoint432
    exact (Complex.continuous_ofReal.comp (continuous_apply i)).add continuous_const
  have hF:ContinuousOn (actualEllPartialIntegrand432 gaugeHs row η z a b S)
      physicalMomentumBox:=
    (actualEllComplexFourierDifferentiableOn432 gaugeHs row w C hA z a b).continuousOn.comp
      hc.continuousOn (fun p hp=>actualEllPartialPointTube432 η w hη hw z S p hp)
  have hk:IsCompact physicalMomentumBox:=by rw [actualOrdinaryEllBoxEq432]; exact isCompact_Icc
  exact hF.integrableOn_compact hk

/-- Actual shifted entry bound and hEll, from tube source and
true reciprocal period, using the complete physical contour
and absolute Fourier summability chain. -/
theorem actualOrdinaryEllAbsFromTube432
    (gaugeHs:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (η w C:ℝ)(hη:0<η)(hw:η<w)(hC:0≤C)
    (hper:ActualEllPhysicalPeriod432 gaugeHs row η)
    (hA:ActualEllPhysicalTubeAnalytic432 gaugeHs row w C):
    ActualOrdinaryEllCoverAbsSummable432 gaugeHs row:=by
  apply actualOrdinaryEllAbsFromActualAnalytic432 gaugeHs row η C hη hC hper
    (actualEllPhysicalSlicesFromTube432 gaugeHs row η w C hη.le hw hA)
    (actualEllPartialIntegrableFromTube432 gaugeHs row η w C hη.le hw hA)
  intro z a b p hp
  rw [←actualEllPartialFullPoint432 η z p]
  exact hA.2 _ (actualEllPartialPointTube432 η w hη.le hw z Finset.univ p hp) a b

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryEllAbsFromTube432
