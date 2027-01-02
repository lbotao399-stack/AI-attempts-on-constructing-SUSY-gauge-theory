import ActualOldOrdinaryBandStripSchwarz432
/-! Real centered momentum nearest-coordinate clamp for the enlarged
complex Fourier strip. Sup norm discrepancy at most twice width;
the physical cube corners are included. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Complex
theorem actualOldOrdinaryGramStripClamp432(w:ℝ)(hw:0<w)(z:HistMomentum)(hz:z∈actualHistoryComplexBox432 w):
    ∃x:Fin 4→ℝ,(∀i,|x i|≤Real.pi) ∧ ‖z-actualHistoryRealEmbed432 x‖≤2*w:=by
  let x:=fun i:Fin 4=>max (-Real.pi) (min Real.pi (z i).re)
  have hx(i:Fin 4):|x i|≤Real.pi:=by
    apply abs_le.mpr
    exact ⟨le_max_left _ _,max_le (by linarith [Real.pi_pos]) (min_le_left _ _)⟩
  refine ⟨x,hx,?_⟩
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  have hr:|(z i).re-x i|≤w:=by
    have h: - (Real.pi+w)<(z i).re ∧ (z i).re<Real.pi+w:=abs_lt.mp (hz i).1
    unfold x
    rcases le_or_gt (z i).re Real.pi with h1|h1
    · rw [min_eq_right h1]
      rcases le_or_gt (-Real.pi) (z i).re with h2|h2
      · rw [max_eq_right h2,sub_self,abs_zero];exact hw.le
      · rw [max_eq_left h2.le,abs_of_nonpos (by linarith)];linarith [h.1]
    · rw [min_eq_left h1.le,max_eq_right (by linarith [Real.pi_pos]),abs_of_nonneg (by linarith)];linarith [h.2]
  calc
    _≤|((z-actualHistoryRealEmbed432 x) i).re|+|((z-actualHistoryRealEmbed432 x) i).im|:=Complex.norm_le_abs_re_add_abs_im _
    _≤2*w:=by simp only [Pi.sub_apply,actualHistoryRealEmbed432,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero];linarith [hr,(hz i).2]
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryGramStripClamp432
