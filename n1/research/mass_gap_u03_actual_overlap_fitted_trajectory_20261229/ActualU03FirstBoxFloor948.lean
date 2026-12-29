import Mathlib

/-! First AP boxes, original overlap_order_vacuum_dec26 Eq.(5).
No uniform empty-marginal sign is inferred from the regular expansion.
The law, nonnegative full density and Haar event mass are literal inputs. -/
noncomputable section
namespace XuGap.ActualU03FirstBoxFloor948
open MeasureTheory Set

theorem event_floor {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (S : Set X) (hS : MeasurableSet S) (F : X → ℝ) (hF : Integrable F μ)
    (b q : ℝ) (hb : 0 ≤ b)
    (hpos : ∀ᵐ x ∂μ, 0 ≤ F x)
    (hbox : ∀ᵐ x ∂μ, x ∈ S → b ≤ F x)
    (hmass : q ≤ (μ S).toReal) :
    b*q ≤ ∫ x,F x ∂μ := by
  calc
    b*q ≤ b*(μ S).toReal := mul_le_mul_of_nonneg_left hmass hb
    _ = ∫ x, S.indicator (fun _ : X => b) x ∂μ := by
      rw [integral_indicator hS, integral_const]
      simp [Measure.real, Measure.restrict_apply, hS, mul_comm]
    _ ≤ _ := by
      apply integral_mono_ae ((integrable_const b).indicator hS) hF
      filter_upwards [hpos,hbox] with x hp hx
      by_cases hs : x ∈ S
      · simpa [hs] using hx hs
      · simpa [hs] using hp

theorem volume_floor (M u a : ℝ) (V : ℕ) (hV : 1 ≤ V)
    (hu : 0<u) (ha : 0<a) :
    Real.exp (-(M-4*Real.log u-6*Real.log a+Real.log 2)*(V:ℝ))
      ≤ (1/2:ℝ)*Real.exp (-M*(V:ℝ))*u^(4*V)*a^(6*V) := by
  have hV' : 1 ≤ (V : ℝ) := by exact_mod_cast hV
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [← Real.exp_log hu, ← Real.exp_log ha, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  have hh : (1/2:ℝ)=Real.exp (-Real.log 2) := by rw [Real.exp_neg,Real.exp_log (by norm_num)]; norm_num
  rw [hh, ←Real.exp_add, ←Real.exp_add, ←Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [Real.log_exp]
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.mpr hV') h2]

/-- One finite actual event, all quantities in original normalization. -/
theorem original_first_box {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (S : Set X) (hS : MeasurableSet S) (F : X → ℝ) (hF : Integrable F μ)
    (M u a : ℝ) (V : ℕ) (hV : 1 ≤ V) (hu : 0<u) (ha : 0<a)
    (hpos : ∀ᵐ x ∂μ, 0 ≤ F x)
    (hbox : ∀ᵐ x ∂μ, x ∈ S →
      (1/2:ℝ)*Real.exp (-M*(V:ℝ))*a^(6*V) ≤ F x)
    (hmass : u^(4*V) ≤ (μ S).toReal) :
    Real.exp (-(M-4*Real.log u-6*Real.log a+Real.log 2)*(V:ℝ))
      ≤ ∫ x,F x ∂μ := by
  have h := event_floor μ S hS F hF _ _ (by positivity) hpos hbox hmass
  exact (volume_floor M u a V hV hu ha).trans (by simpa [mul_comm,mul_left_comm,mul_assoc] using h)

end XuGap.ActualU03FirstBoxFloor948
end
#print axioms XuGap.ActualU03FirstBoxFloor948.event_floor
#print axioms XuGap.ActualU03FirstBoxFloor948.volume_floor
#print axioms XuGap.ActualU03FirstBoxFloor948.original_first_box
