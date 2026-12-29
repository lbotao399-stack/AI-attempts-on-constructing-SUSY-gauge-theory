import CriticalLine

/-! Extract the linear coefficient at zero before evaluating the
positive-mass row strength. The analytic estimates for the extracted
series and the first coefficient are hypotheses. -/

noncomputable section
open scoped Matrix
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.PositiveHistory
set_option maxHeartbeats 1600000

theorem response_tail (u : ℕ → ℝ) {ρ r T A : ℝ} (hr : 0 ≤ r)
    (hρ : ρ = r^2) (hle : r ≤ 1)
    (ht : HasSum (fun j => u j * ρ^(j+2)) T)
    (ha : HasSum (fun j => |u j| * r^(j+2)) A) :
    T ≤ ρ * A := by
  refine hasSum_le ?_ ht (ha.mul_left ρ)
  intro j
  dsimp
  rw [hρ,pow_add,pow_add]
  have h : r^2 ≤ r := by nlinarith
  calc
    _ ≤ |u j| * (r^j * (r^2)^2) := by
      apply mul_le_mul (le_abs_self _) _ (by positivity) (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg r) h j) (by positivity)
    _ = _ := by ring

theorem response_quotient {ρ Z D T A Y B : ℝ} (hρ : 0 < ρ)
    (hz : 1/2 ≤ Z) (hD : D ≤ B) (hB : 0 ≤ B) (hA : A ≤ 1)
    (ht : T ≤ ρ*A) (hy : Z * Y = ρ*D + T) :
    Y ≤ 2*ρ*(B+1) := by
  apply le_of_mul_le_mul_left _ (by linarith : 0 < Z)
  rw [hy]
  calc
    _ ≤ ρ*B + ρ*1 := add_le_add (mul_le_mul_of_nonneg_left hD hρ.le)
      (ht.trans (mul_le_mul_of_nonneg_left hA hρ.le))
    _ = 1/2 * (2*ρ*(B+1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hz (by positivity)

variable {Ω : Type*} [MeasurableSpace Ω]
  (s : ActualU1ResidualStage) (μ : Measure Ω)
  (links : Ω → s.reference.gaugeConfig) (v : Ω → s.reference.slots → ℂ)

def pairedReading (ω : Ω) : ℝ :=
  (((v ω ᵥ* centered (links ω) s.mass) ⬝ᵥ star (v ω))).re

theorem paired_mean_identity (hl : Measurable links) (hr : 0 < s.rho) :
    (∫ ω, pairedReading s links v ω ∂sea s.reference μ links s.mass) =
    s.mass * (∫ ω, rowSize (v ω ᵥ* centered (links ω) s.mass)^2
      ∂sea s.reference μ links s.mass) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [stage_admitted s μ links hl] with ω had
  exact center_reading _ _ _ had (residual_mass_pos s hr) _

theorem inverse_from_response (hl : Measurable links) (hr : 0 < s.rho)
    (hi : Integrable (fun ω => rowSize (v ω)^2) (sea s.reference μ links s.mass))
    (hj : Integrable (fun ω => rowSize (v ω ᵥ* centered (links ω) s.mass)^2)
      (sea s.reference μ links s.mass))
    {r D T A Z B : ℝ} (u : ℕ → ℝ) (hr0 : 0 ≤ r) (hρ : s.rho = r^2) (hle : r ≤ 1)
    (ht : HasSum (fun j => u j * s.rho^(j+2)) T)
    (ha : HasSum (fun j => |u j| * r^(j+2)) A)
    (hz : 1/2 ≤ Z) (hD : D ≤ B) (hB : 0 ≤ B) (hA : A ≤ 1)
    (hy : Z * (∫ ω, pairedReading s links v ω ∂sea s.reference μ links s.mass)
        = s.rho * D + T) :
    Integrable (fun ω => strength s links v ω ^ 2) (sea s.reference μ links s.mass) ∧
    (∫ ω, strength s links v ω ^ 2 ∂sea s.reference μ links s.mass) ≤
      (∫ ω, rowSize (v ω)^2 ∂sea s.reference μ links s.mass) +
        2 * (B+1) / s.reference.spacing := by
  have q := response_quotient hr hz hD hB hA (response_tail u hr0 hρ hle ht ha) hy
  rw [paired_mean_identity s μ links v hl hr] at q
  have hc := integrated_center s μ links v hl hr hi hj
  refine ⟨hc.1,hc.2.trans_le (add_le_add le_rfl ?_)⟩
  refine (mul_le_of_le_one_left
    (integral_nonneg (fun _ => sq_nonneg _)) (sub_le_self _ (sq_nonneg s.mass))).trans ?_
  apply le_of_mul_le_mul_left _ (residual_mass_pos s hr)
  refine q.trans_eq ?_
  have ha' := s.reference.spacing_pos
  unfold ActualU1ResidualStage.mass
  field_simp
  ring

#print axioms XuGap.PositiveHistory.response_tail
#print axioms XuGap.PositiveHistory.response_quotient
#print axioms XuGap.PositiveHistory.paired_mean_identity
#print axioms XuGap.PositiveHistory.inverse_from_response

end XuGap.PositiveHistory
