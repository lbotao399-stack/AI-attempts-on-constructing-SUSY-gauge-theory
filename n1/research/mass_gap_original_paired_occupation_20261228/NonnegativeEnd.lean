import XuGap.PairedFrame

/-!
# Sign continuation up to a possibly singular endpoint
-/

noncomputable section
open Matrix
open scoped ComplexConjugate Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

open scoped ComplexOrder

theorem nonnegative_end {f : ℝ → ℂ} (hc : Continuous f)
    (hr : ∀ t, conj (f t) = f t) (h0 : 0 < f 0)
    (hn : ∀ t, 0 ≤ t → t < 1 → f t ≠ 0) : 0 ≤ f 1 := by
  refine Complex.nonneg_iff.mpr ⟨?_,(Complex.conj_eq_iff_im.mp (hr 1)).symm⟩
  have hc' : Continuous (fun t => (f t).re) := Complex.continuous_re.comp hc
  apply le_of_not_gt
  intro he
  have hh : 0 ∈ Set.Icc (f 1).re (f 0).re := ⟨he.le,(Complex.pos_iff.mp h0).1.le⟩
  obtain ⟨t,⟨ht,hu⟩,hv⟩ := intermediate_value_Icc' zero_le_one hc'.continuousOn hh
  change (f t).re = 0 at hv
  have ht1 : t < 1 := lt_of_le_of_ne hu (by rintro rfl; exact he.ne hv)
  exact hn t ht ht1 (Complex.ext hv (Complex.conj_eq_iff_im.mp (hr t)))

theorem positive_end {f : ℝ → ℂ} (hc : Continuous f)
    (hr : ∀ t, conj (f t) = f t) (h0 : 0 < f 0)
    (hn : ∀ t, f t ≠ 0) : 0 < f 1 :=
  lt_of_le_of_ne (nonnegative_end hc hr h0 (fun t _ _ => hn t)) (hn 1).symm

end XuGap

#print axioms XuGap.nonnegative_end
#print axioms XuGap.positive_end
