import ActualOrdinaryEllContourFactor432
import ActualOrdinaryEllTubeToAbsolute432
import ActualPhysicalSymbolCoverFourier432
import ActualModifiedHistoryMetricCompactBox432

/-! Actual scalar physical four-axis contour price. Reuse the
literal existing actual Fourier box, shift-height, insertNth,
rectangle, factor and geometric-cover source. No globally
periodic principal formula is required. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Set Complex MeasureTheory
open scoped BigOperators Interval Topology

def actualPhysicalScalarComplexMode432 (f:HistMomentum→ℂ)(z:LiftVector)(p:HistMomentum):ℂ:=
  Complex.exp (-Complex.I*actualEllComplexDot432 p z)*f p

def actualPhysicalScalarPartialMode432 (f:HistMomentum→ℂ)(η:ℝ)(z:LiftVector)
    (S:Finset (Fin 4))(p:Momentum):ℂ:=
  actualPhysicalScalarComplexMode432 f z (actualEllPartialPoint432 η z S p)

def ActualPhysicalScalarLocalSeam432 (f:HistMomentum→ℂ)(w:ℝ):Prop:=
  ∀p i,p∈actualHistoryComplexBox432 w→
    actualHistoryMomentumTranslate432 p (Pi.single i 1)∈actualHistoryComplexBox432 w→
    f (actualHistoryMomentumTranslate432 p (Pi.single i 1))=f p

theorem actualPhysicalScalarPartialBox432 (η w:ℝ)(hη:0≤η)(hw:η<w)
    (z:LiftVector)(S:Finset (Fin 4))(p:Momentum)(hp:p∈physicalMomentumBox):
    actualEllPartialPoint432 η z S p∈actualHistoryComplexBox432 w:=by
  intro i
  unfold actualEllPartialPoint432
  have hP:=abs_le.mpr (hp i)
  by_cases hi:i∈S
  · constructor
    · simpa [hi,Complex.mul_re] using hP.trans_lt (by linarith)
    · simpa [hi,Complex.mul_im] using (actualEllHeightAbs432 η hη z i).trans_lt hw
  · constructor
    · simpa [hi] using hP.trans_lt (by linarith)
    · simpa [hi] using hη.trans_lt hw

theorem actualPhysicalScalarSliceBox432 (η w:ℝ)(hη:0≤η)(hw:η<w)
    (z:LiftVector)(S:Finset (Fin 4))(i:Fin 4)(y:Fin 3→ℝ)
    (hy:y∈actualFourierRestBox432)
    (t:ℂ)(ht:t∈uIcc (-Real.pi) Real.pi ×ℂ
      uIcc 0 (actualEllFourierHeight432 η z i)):
    Function.update (actualEllPartialPoint432 η z S (i.insertNth 0 y)) i t∈
      actualHistoryComplexBox432 w:=by
  have hp:i.insertNth 0 y∈physicalMomentumBox:=by
    intro j
    by_cases hj:j=i
    · subst j
      simp [Fin.insertNth_apply_same,Real.pi_pos.le]
    · obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hj
      simpa [Fin.insertNth_apply_succAbove] using
        (show -Real.pi≤y k ∧ y k≤Real.pi from ⟨hy.1 k,hy.2 k⟩)
  intro j
  by_cases hj:j=i
  · subst j
    simp only [Function.update_same]
    have hv:|actualEllFourierHeight432 η z i|≤η:=actualEllHeightAbs432 η hη z i
    have hm:=ht.2
    have hl:-η≤t.im:=le_trans (le_min (by linarith) (abs_le.mp hv).1) hm.1
    have hu:t.im≤η:=le_trans hm.2 (max_le hη (abs_le.mp hv).2)
    have hRe:|t.re|≤Real.pi:=by
      have h:=ht.1
      simpa [uIcc_of_le (by linarith [Real.pi_pos]),←abs_le] using h
    exact ⟨hRe.trans_lt (by linarith),(abs_le.mpr ⟨hl,hu⟩).trans_lt hw⟩
  · rw [Function.update_noteq hj]
    exact actualPhysicalScalarPartialBox432 η w hη hw z S _ hp j

theorem actualPhysicalScalarModeDiff432 (f:HistMomentum→ℂ)(w:ℝ)
    (hA:DifferentiableOn ℂ f (actualHistoryComplexBox432 w))(z:LiftVector):
    DifferentiableOn ℂ (actualPhysicalScalarComplexMode432 f z)
      (actualHistoryComplexBox432 w):=by
  have hdot:Differentiable ℂ (fun p:HistMomentum=>actualEllComplexDot432 p z):=by
    unfold actualEllComplexDot432
    apply Differentiable.fun_sum
    intro i _
    exact (differentiable_apply i).mul_const _
  unfold actualPhysicalScalarComplexMode432
  exact (Complex.differentiable_exp.comp (hdot.const_mul _)).differentiableOn.mul hA

theorem actualPhysicalScalarModeUpdateSeam432 (f:HistMomentum→ℂ)(w:ℝ)
    (h:ActualPhysicalScalarLocalSeam432 f w)(z:LiftVector)(p:HistMomentum)(i:Fin 4)
    (hp:p∈actualHistoryComplexBox432 w)
    (hq:Function.update p i (p i+(2*Real.pi:ℂ))∈actualHistoryComplexBox432 w):
    actualPhysicalScalarComplexMode432 f z (Function.update p i (p i+(2*Real.pi:ℂ)))=
      actualPhysicalScalarComplexMode432 f z p:=by
  have he:actualHistoryMomentumTranslate432 p (Pi.single i 1)=
      Function.update p i (p i+(2*Real.pi:ℂ)):=by
    funext j
    by_cases hj:j=i <;> simp [hj,actualHistoryMomentumTranslate432,Pi.single_apply]
  have hs:=h p i hp (he.symm ▸ hq)
  rw [he] at hs
  unfold actualPhysicalScalarComplexMode432
  rw [hs,actualEllComplexDotUpdate432,mul_add,Complex.exp_add]
  have hphase:-Complex.I*((2*Real.pi:ℂ)*(z i:ℂ))=
      ((-(z i):ℤ):ℂ)*(2*Real.pi*Complex.I):=by push_cast; ring
  rw [hphase,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem actualPhysicalScalarAllAxesShift432 (f:HistMomentum→ℂ)(η w:ℝ)
    (hη:0<η)(hw:η<w)
    (hA:DifferentiableOn ℂ f (actualHistoryComplexBox432 w))
    (hS:ActualPhysicalScalarLocalSeam432 f w)(z:LiftVector):
    (∫p in physicalMomentumBox,actualPhysicalScalarPartialMode432 f η z ∅ p)=
      ∫p in physicalMomentumBox,actualPhysicalScalarPartialMode432 f η z Finset.univ p:=by
  have hInt (S:Finset (Fin 4)):IntegrableOn
      (actualPhysicalScalarPartialMode432 f η z S) physicalMomentumBox:=by
    have hc:Continuous (actualEllPartialPoint432 η z S):=by
      apply continuous_pi
      intro i
      unfold actualEllPartialPoint432
      exact (Complex.continuous_ofReal.comp (continuous_apply i)).add continuous_const
    have hF:ContinuousOn (actualPhysicalScalarPartialMode432 f η z S) physicalMomentumBox:=
      (actualPhysicalScalarModeDiff432 f w hA z).continuousOn.comp
        hc.continuousOn (fun p hp=>actualPhysicalScalarPartialBox432 η w hη.le hw z S p hp)
    exact hF.integrableOn_compact (by rw [actualOrdinaryEllBoxEq432]; exact isCompact_Icc)
  have hStep (S:Finset (Fin 4))(i:Fin 4)(hi:i∉S):
      (∫p in physicalMomentumBox,actualPhysicalScalarPartialMode432 f η z S p)=
        ∫p in physicalMomentumBox,actualPhysicalScalarPartialMode432 f η z (insert i S) p:=by
    apply actualPhysicalFourierBoxSliceShift432 _ _ (hInt S) (hInt (insert i S)) i
    intro y hy
    let base:=actualEllPartialPoint432 η z S (i.insertNth 0 y)
    let F:=fun t=>actualPhysicalScalarComplexMode432 f z (Function.update base i t)
    have hd:Differentiable ℂ (fun t:ℂ=>Function.update base i t):=by
      apply differentiable_pi.mpr; intro j
      by_cases h:j=i
      · subst j; simpa using (differentiable_id:Differentiable ℂ (fun t:ℂ=>t))
      · simpa [Function.update_noteq h] using
          (differentiable_const (c:=base j):Differentiable ℂ (fun _:ℂ=>base j))
    have hol:DifferentiableOn ℂ F (uIcc (-Real.pi) Real.pi ×ℂ
        uIcc 0 (actualEllFourierHeight432 η z i)):=
      (actualPhysicalScalarModeDiff432 f w hA z).comp hd.differentiableOn
        (fun t ht=>actualPhysicalScalarSliceBox432 η w hη.le hw z S i y hy t ht)
    have hSide (v:ℝ)(hv:v∈uIcc 0 (actualEllFourierHeight432 η z i)):
        F ((Real.pi:ℂ)+(v:ℂ)*Complex.I)=F ((-Real.pi:ℝ)+(v:ℂ)*Complex.I):=by
      let q:=Function.update base i ((-Real.pi:ℝ)+(v:ℂ)*Complex.I)
      have hq:q∈actualHistoryComplexBox432 w:=
        actualPhysicalScalarSliceBox432 η w hη.le hw z S i y hy _
          (by constructor <;> simp [Complex.mul_re,Complex.mul_im,hv,Real.pi_pos.le])
      have hq':Function.update base i ((Real.pi:ℂ)+(v:ℂ)*Complex.I)∈actualHistoryComplexBox432 w:=
        actualPhysicalScalarSliceBox432 η w hη.le hw z S i y hy _
          (by constructor <;> simp [Complex.mul_re,Complex.mul_im,hv,Real.pi_pos.le])
      have he:Function.update q i (q i+(2*Real.pi:ℂ))=
        Function.update base i ((Real.pi:ℂ)+(v:ℂ)*Complex.I):=by
        funext j
        by_cases hj:j=i
        · subst j; simp [q] <;> push_cast <;> ring
        · simp [q,Function.update_noteq hj]
      unfold F
      rw [←he]
      exact actualPhysicalScalarModeUpdateSeam432 f w hS z q i hq (he.symm ▸ hq')
    have hs:=actualPeriodicFourierHorizontalShift432 F (-Real.pi) Real.pi 0
      (actualEllFourierHeight432 η z i) hol hSide
    simpa [F,base,actualPhysicalScalarPartialMode432,
      actualEllPartialPointInsert432 η z S i hi,
      actualEllPartialPointShiftInsert432 η z S i hi] using hs
  have hAll (S:Finset (Fin 4)):
      (∫p in physicalMomentumBox,actualPhysicalScalarPartialMode432 f η z ∅ p)=
       ∫p in physicalMomentumBox,actualPhysicalScalarPartialMode432 f η z S p:=by
    induction S using Finset.induction_on with
    | empty=>rfl
    | insert i S hi ih=>exact ih.trans (hStep S i hi)
  exact hAll Finset.univ

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPhysicalScalarAllAxesShift432
