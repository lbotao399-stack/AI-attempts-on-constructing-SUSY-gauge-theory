import SeaOpposite
import SeaBound

/-! The true probability average of the low-bin absolute values.
The cutoff is applied on the original height, in units of spacing. -/

noncomputable section
open scoped Matrix
open Finset MeasureTheory XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.PositiveHistory
set_option maxHeartbeats 1500000

variable {Ω : Type*} [MeasurableSpace Ω]

theorem square_mean (ν : Measure Ω) (P F G : Ω → ℝ) {R E : ℝ} (hR : 0 ≤ R)
    (hi : AEStronglyMeasurable P ν)
    (h : ∀ᵐ ω ∂ν, 0 ≤ P ω ∧ P ω ≤ R * (F ω * G ω))
    (hf : Integrable (fun ω => F ω ^ 2) ν) (hg : Integrable (fun ω => G ω ^ 2) ν)
    (hF : (∫ ω, F ω ^ 2 ∂ν) ≤ E) (hG : (∫ ω, G ω ^ 2 ∂ν) ≤ E) :
    Integrable P ν ∧ (∫ ω, P ω ∂ν) ≤ R * E := by
  let A := fun ω => R * (F ω ^ 2 + G ω ^ 2) / 2
  have hA : Integrable A ν := ((hf.add hg).const_mul R).div_const _
  have h1 : ∀ᵐ ω ∂ν, ‖P ω‖ ≤ A ω := by
    filter_upwards [h] with ω hw
    rw [Real.norm_eq_abs,abs_of_nonneg hw.1]
    refine hw.2.trans ?_
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hR
    nlinarith [sq_nonneg (F ω-G ω)]
  have hP := hA.mono' hi h1
  refine ⟨hP,(integral_mono_ae hP hA ?_).trans ?_⟩
  · filter_upwards [h1] with ω hw
    exact (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at hw)
  · unfold A
    rw [integral_div,integral_const_mul,integral_add hf hg]
    exact le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add hF hG) hR) (by norm_num : (0:ℝ) ≤ 2))
      (by exact le_of_eq (by ring))

variable (s : ActualU1ResidualStage) (μ : Measure Ω) (links : Ω → s.reference.gaugeConfig)
    (v u : Ω → s.reference.slots → ℂ)

def strength (ω : Ω) : ℝ := rowSize (v ω ᵥ* (s.D (links ω))⁻¹)

def window (κ : ℝ) (ω : Ω) : ℝ :=
  ∑ c ∈ heights (links ω) with c ≤ s.reference.spacing * κ,
    ‖binPair (links ω) s.mass c (v ω) (u ω)‖

theorem integrated_opposite (hl : Measurable links) (hr : 0 < s.rho)
    (hv : ∀ ω, v ω ᵥ* chir = -(v ω)) (hu : ∀ ω, u ω ᵥ* chir = u ω)
    {P κ : ℝ} (hk : 0 ≤ κ)
    (hi : AEStronglyMeasurable (window s links v u κ) (sea s.reference μ links s.mass))
    (h1 : Integrable (fun ω => strength s links v ω ^ 2) (sea s.reference μ links s.mass))
    (h2 : Integrable (fun ω => strength s links u ω ^ 2) (sea s.reference μ links s.mass))
    (e1 : (∫ ω, strength s links v ω ^ 2 ∂sea s.reference μ links s.mass)
      ≤ P / s.reference.spacing)
    (e2 : (∫ ω, strength s links u ω ^ 2 ∂sea s.reference μ links s.mass)
      ≤ P / s.reference.spacing) :
    Integrable (window s links v u κ) (sea s.reference μ links s.mass) ∧
    (∫ ω, window s links v u κ ω ∂sea s.reference μ links s.mass) ≤ (1-s.mass) * κ * P := by
  have ha := s.reference.spacing_pos
  have hq := mul_nonneg ha.le hk
  have hm := residual_mass_pos s hr
  have hm' : s.mass ≤ 1 := s.mass_le_one
  have ht := mul_nonneg (sub_nonneg.mpr hm') hq
  have he : (1-s.mass) * (s.reference.spacing*κ) * (P / s.reference.spacing) =
      (1-s.mass) * κ * P := by field_simp; ring
  rw [← he]
  refine square_mean _ _ _ _ ht hi ?_ h1 h2 e1 e2
  filter_upwards [stage_admitted s μ links hl] with ω had
  exact ⟨sum_nonneg fun _ _ => norm_nonneg _,
    opposite_window _ _ _ had hm hm' _ _ (hv ω) (hu ω) _ hq⟩

theorem integrated_center (hl : Measurable links) (hr : 0 < s.rho)
    (hi : Integrable (fun ω => rowSize (v ω)^2) (sea s.reference μ links s.mass))
    (hj : Integrable (fun ω => rowSize (v ω ᵥ* centered (links ω) s.mass)^2)
      (sea s.reference μ links s.mass)) :
    Integrable (fun ω => strength s links v ω ^ 2) (sea s.reference μ links s.mass) ∧
    (∫ ω, strength s links v ω ^ 2 ∂sea s.reference μ links s.mass) =
      (∫ ω, rowSize (v ω)^2 ∂sea s.reference μ links s.mass) +
      (1-s.mass^2) * (∫ ω, rowSize (v ω ᵥ* centered (links ω) s.mass)^2
        ∂sea s.reference μ links s.mass) := by
  have h : (fun ω => strength s links v ω ^ 2) =ᵐ[sea s.reference μ links s.mass]
      (fun ω => rowSize (v ω)^2 + (1-s.mass^2) *
        rowSize (v ω ᵥ* centered (links ω) s.mass)^2) := by
    filter_upwards [stage_admitted s μ links hl] with ω ha
    exact row_conversion _ _ _ ha (residual_mass_pos s hr) _
  constructor
  · exact (hi.add (hj.const_mul _)).congr h.symm
  · rw [integral_congr_ae h,integral_add hi (hj.const_mul _),integral_const_mul]

#print axioms XuGap.PositiveHistory.square_mean
#print axioms XuGap.PositiveHistory.integrated_opposite
#print axioms XuGap.PositiveHistory.integrated_center

end XuGap.PositiveHistory
