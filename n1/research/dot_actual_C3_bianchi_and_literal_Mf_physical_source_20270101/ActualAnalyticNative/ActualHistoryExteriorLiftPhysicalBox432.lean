import ActualHistoryExteriorLiftLocalInduction432
import ActualModifiedHistoryMetricCompactBox432

/-! Literal actual physical complex principal box is open and
preserves coordinate-zero evaluation and real segment shrink.
This discharges geometric domain receipts of the native C3 lift
recursion, with no new arbitrary analytic box. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped Topology BigOperators

theorem actualHistoryExteriorPhysicalBoxDomain432 (w:ℝ)(hw:0<w)(hw':w<Real.pi):
    ActualHistLiftLocalDomain432 (actualHistoryComplexBox432 w):=by
  constructor
  · rw [show actualHistoryComplexBox432 w = (⋂ i:Fin 4,
        {p:HistMomentum | |(p i).re|<Real.pi+w} ∩ {p:HistMomentum | |(p i).im|<w}) by
      ext p; simp [actualHistoryComplexBox432]]
    apply isOpen_iInter_of_finite
    intro i
    apply IsOpen.inter
    · exact isOpen_lt (Complex.continuous_re.comp (continuous_apply i)).abs continuous_const
    · exact isOpen_lt (Complex.continuous_im.comp (continuous_apply i)).abs continuous_const
  · intro p hp a
    intro i
    by_cases h:i=a
    · subst i
      simp only [Function.update_self,Complex.zero_re,Complex.zero_im,abs_zero]
      exact ⟨by linarith [Real.pi_pos],hw⟩
    · simpa [Function.update_of_ne h] using hp i
  · intro p hp a t ht
    rw [uIcc_of_le (by norm_num:(0:ℝ)≤1)] at ht
    intro i
    by_cases h:i=a
    · subst i
      have hRe:|t*(p a).re|≤|(p a).re|:=by
        rw [abs_mul,abs_of_nonneg ht.1]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2 (abs_nonneg ((p a).re))
      have hIm:|t*(p a).im|≤|(p a).im|:=by
        rw [abs_mul,abs_of_nonneg ht.1]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2 (abs_nonneg ((p a).im))
      simp only [histMomentumLine,Function.update_self,Complex.mul_re,Complex.mul_im,
        Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,zero_add,mul_zero,add_zero]
      exact ⟨hRe.trans_lt (hp a).1,hIm.trans_lt (hp a).2⟩
    · simpa [histMomentumLine,Function.update_of_ne h] using hp i
  · intro p hp a
    exact (hp a).1.trans (by linarith)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistoryExteriorPhysicalBoxDomain432
