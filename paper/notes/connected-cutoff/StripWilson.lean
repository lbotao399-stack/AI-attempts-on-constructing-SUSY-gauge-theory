import StripMassLaw
import ThermalReading

/-! # Original Wilson comparison for the physical transfer numerator

Only the original law pays a ratio of massive to massless partitions.
The residual compares two positive-mass *normalizations* of the same
massless insertion. Its smallness is a separate question.
-/
namespace Paper.Reflection
open MeasureTheory Occupied
open scoped ComplexOrder
noncomputable section

variable {N : ℕ+} (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)
    (O : GaugeField (N*2) → Grassmann N)

def stripMassResidual (m : ℝ) : ℂ :=
  let μ := weightLaw (wilsonFamily N β hw)
  let ν := stripLaw (opposite N) (8 * Real.log (N.val:ℝ)^2)
    ⌈3072 * Real.log (N.val:ℝ)^2⌉₊ μ
  baseMoment (opposite N) ν O / (massPartition (opposite N) ν m : ℂ) -
    baseMoment (opposite N) μ O / (massPartition (opposite N) μ m : ℂ)

theorem strip_mass_wilson (hN : Even N.val) (ht : Tame O)
    {m B : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hB : 0 ≤ B)
    (hO : ∀ U : GaugeField (N*2), ∀ f : Grassmann N →ₗ[ℂ] ℂ, ∀ M : ℝ, 0 ≤ M →
      (∀ l : List (Component N), ‖f (word l)‖ ≤ (Real.sqrt m)⁻¹ ^ l.length * M) →
        ‖f (O U)‖ ≤ B * M)
    (p d : ℕ) (hd : m⁻¹ ≤ (N.val:ℝ)^d)
    (hp : ((p+d+9:ℕ):ℝ) ≤ Real.log (N.val:ℝ))
    (hn : 0 ≤ transferMoment (opposite N) β w O) {s : ℂ} (hs : 0 ≤ s) :
    let μ := weightLaw (wilsonFamily N β hw)
    ∃ z : ℂ, 0 ≤ z ∧ ‖z - expectation β w O‖ ≤
      (massPartition (opposite N) μ m / massPartition (opposite N) μ 0) *
        (B * heatError N p + ‖stripMassResidual β hw O m + s‖) := by
  intro μ
  let c := opposite N
  let t := 8 * Real.log (N.val:ℝ)^2
  let j := ⌈3072 * Real.log (N.val:ℝ)^2⌉₊
  let ν := stripLaw c t j μ
  have hr := weightLaw_regular (wilsonFamily N β hw)
  have h0 := weightLaw_vacuum (wilsonFamily N β hw) c
  have hv := stripLaw_regular c t j μ hr
  have hv0 := stripLaw_vacuum_pos c t j μ hr (original_mass_pos c hr h0 hm hm1)
  have ht' : 0 ≤ heatMoment c ν O := by
    have he : (2:ℂ)^(6*N.val^4) * heatMoment c ν O = transferMoment c β w O :=
      thermal_integral c β hw O hN
    have ha : 0 < (2:ℂ)^(6*N.val^4) := pow_pos (by norm_num) _
    have hb := div_nonneg hn ha.le
    change 0 ≤ transferMoment c β w O / _ at hb
    rwa [← he,mul_div_cancel_left₀ _ ha.ne'] at hb
  rw [weightLaw_expectation β hw O]
  unfold stripMassResidual
  dsimp only
  rw [sub_add_eq_add_sub]
  exact strip_mass_original c hr h0 hv O ht hm hm1 hB hO p d hd hp hv0 ht' hs

end
end Paper.Reflection
