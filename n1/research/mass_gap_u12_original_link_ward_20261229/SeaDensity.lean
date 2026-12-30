import XuGap.SeaHistory

/-!
# Transferring integrability in both directions

The positive density is for complete histories. No disintegration
or independence of the row, the observable and the links is used.
-/

noncomputable section
open scoped ENNReal
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.Measured.Sea

variable {n : ℕ} [NeZero n] {Ω : Type} [MeasurableSpace Ω]
    (D : History n Ω) (β m : ℝ) (e : Even n) (hm : 0 < m)

include e hm

theorem History.integrable_iff (g F : Ω → ℂ)
    (h : ∀ z, gaugeDensity β (D.link z) ≠ 0 → F z = vacuum (D.link z) m * g z) :
    Integrable g (D.tilt β m) ↔
      Integrable (fun z => (gaugeDensity β (D.link z):ℂ) * F z) D.base := by
  have hw : Measurable (fun z => weightAt β m (D.link z)) :=
    (weight_cont β m e).measurable.comp D.measurable
  rw [tilt,integrable_withDensity_iff_integrable_smul'
    hw.ennreal_ofReal (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have ht : (total n β m:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (total_pos β m e hm).ne'
  have ht' (z : Ω) :
      (ENNReal.ofReal (weightAt β m (D.link z))).toReal • g z =
        (gaugeDensity β (D.link z):ℂ) * F z / (total n β m:ℂ) := by
    rw [ENNReal.toReal_ofReal (weight_sign β m e hm _),Complex.real_smul,weightAt,
      Complex.ofReal_div,density_cast β m e,div_mul_eq_mul_div]
    by_cases ha : gaugeDensity β (D.link z) = 0
    · simp [ha]
    · rw [h z ha,mul_assoc]
  constructor
  · intro hi
    apply (hi.mul_const (total n β m : ℂ)).congr
    exact Filter.Eventually.of_forall fun z =>
      (congrArg (fun x => x * (total n β m:ℂ)) (ht' z)).trans (div_mul_cancel₀ _ ht)
  · intro hi
    exact (hi.div_const (total n β m : ℂ)).congr
      (Filter.Eventually.of_forall fun z => (ht' z).symm)

#print axioms XuGap.Measured.Sea.History.integrable_iff

end XuGap.Measured.Sea
