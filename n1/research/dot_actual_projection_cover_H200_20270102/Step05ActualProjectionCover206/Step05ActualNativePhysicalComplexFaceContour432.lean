import ActualOldScalarBoxContourRebind432

/-! Exact physical four-axis contour shift with only the true opposite-face
seam, sufficient for the regular old occupied projection. No extension
of the pole, no assumption of a global complex periodic continuation. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Set Complex MeasureTheory
open scoped BigOperators Interval Topology
theorem rawTopNativePhysicalComplexFaceAllAxesShift432 (f:HistMomentum→ℂ)(η w:ℝ)
    (hη:0<η)(hw:η<w)
    (hA:DifferentiableOn ℂ f (actualHistoryComplexBox432 w))
    (hS:∀p:HistMomentum,∀i:Fin 4,(p i).re= -Real.pi→
      (∀j,|(p j).re|≤Real.pi)→(∀j,|(p j).im|≤η)→
      f (actualHistoryMomentumTranslate432 p (Pi.single i 1))=f p)(z:LiftVector):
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
      · simpa [Function.update_of_ne h] using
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
        · simp [q,Function.update_of_ne hj]
      unfold F
      rw [←he]
      have hp:i.insertNth 0 y∈physicalMomentumBox:=by
        intro j
        by_cases hj:j=i
        · subst j;simp [Fin.insertNth_apply_same,Real.pi_pos.le]
        · obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hj
          simpa [Fin.insertNth_apply_succAbove] using (show -Real.pi≤y k ∧ y k≤Real.pi from ⟨hy.1 k,hy.2 k⟩)
      have hre:(q i).re= -Real.pi:=by simp [q,Complex.mul_re]
      have hx(j:Fin 4):|(q j).re|≤Real.pi:=by
        by_cases hj:j=i
        · subst j;rw [hre,abs_neg,abs_of_nonneg Real.pi_pos.le]
        · have hh:=abs_le.mpr (hp j)
          simp only [q,Function.update_of_ne hj,base,actualEllPartialPoint432]
          by_cases h:j∈S <;> simpa [h,Complex.mul_re] using hh
      have hyq(j:Fin 4):|(q j).im|≤η:=by
        by_cases hj:j=i
        · subst j
          have H:=actualEllHeightAbs432 η hη.le z i
          have hl: -η≤v:=le_trans (le_min (by linarith) (abs_le.mp H).1) hv.1
          have hu:v≤η:=le_trans hv.2 (max_le hη.le (abs_le.mp H).2)
          simpa [q,Complex.mul_im] using abs_le.mpr ⟨hl,hu⟩
        · simp only [q,Function.update_of_ne hj,base,actualEllPartialPoint432]
          by_cases h:j∈S
          · simpa [h,Complex.mul_im] using actualEllHeightAbs432 η hη.le z j
          · simp [h,hη.le]
      have hTranslate:actualHistoryMomentumTranslate432 q (Pi.single i 1)=
          Function.update q i (q i+(2*Real.pi:ℂ)):=by
        funext j
        by_cases hj:j=i <;> simp [hj,actualHistoryMomentumTranslate432,Pi.single_apply]
      have hs:=hS q i hre hx hyq
      rw [hTranslate] at hs
      unfold actualPhysicalScalarComplexMode432
      rw [hs,actualEllComplexDotUpdate432,mul_add,Complex.exp_add]
      have hphase:-Complex.I*((2*Real.pi:ℂ)*(z i:ℂ))=
          ((-(z i):ℤ):ℂ)*(2*Real.pi*Complex.I):=by push_cast;ring
      rw [hphase,Complex.exp_int_mul_two_pi_mul_I,mul_one]
    have hs:=actualPeriodicFourierHorizontalShift432 F (-Real.pi) Real.pi 0
      (actualEllFourierHeight432 η z i) hol hSide
    dsimp only [F,base] at hs
    simp only [Complex.ofReal_zero,zero_mul,add_zero] at hs
    simp_rw [←actualEllPartialPointInsert432 η z S i hi, ←actualEllPartialPointShiftInsert432 η z S i hi] at hs
    exact hs
  have hAll (S:Finset (Fin 4)):
      (∫p in physicalMomentumBox,actualPhysicalScalarPartialMode432 f η z ∅ p)=
       ∫p in physicalMomentumBox,actualPhysicalScalarPartialMode432 f η z S p:=by
    induction S using Finset.induction_on with
    | empty=>rfl
    | insert i S hi ih=>exact ih.trans (hStep S i hi)
  exact hAll Finset.univ

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalComplexFaceAllAxesShift432
