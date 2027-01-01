import ChargeLimit.NeutralPressure
import ChargeLimit.NeutralSlope
import ChargeLimit.PressureGrowth

/-! The single opposite-pair input pays for the volume and is
equivalent to growth control of the restricted coefficient. -/
noncomputable section
open Paper Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Neutral
open Ordered
variable {N : ℕ+} {a R δ : ℝ} {k n : ℕ}
open Separated (ward Slow smear radius SpaceGap series)
open Susceptibility (Window)

variable {P : Regulators} {l : Fin 1 → Paper.Field} {u v d : ℕ → ℂ} {e : Option Bool}
  {g : 𝓢(Points 2,ℂ)} {K : Set (Points 2)} {α : Fin 4} {r : Fin 2}

open Susceptibility (Volume)
open ScalarMass (pairsCount)

lemma volume (h : P.Scaling) (hw : Window P) (hr : Opposite P) : Volume P := by
  apply ((Slow.constant h 196).mul hr).mono (Eventually.of_forall fun _ => by positivity)
  filter_upwards [hw,Pressure.large h] with n hn hN
  have he := (extensive (P.β n) h.cutoff hn hN).trans (Complex.re_le_norm _)
  rw [Susceptibility.rank]
  unfold Pressure.rate at he
  linarith

theorem equivalent (h : P.Scaling) (hw : Window P) : Opposite P ↔ Retained P := by
  refine ⟨fun hr => retain h hw (volume h hw hr) hr,fun he => ?_⟩
  apply Slow.mono he (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [hw,Pressure.large h] with n hn hN
  have hv := integrated (P.β n) h.cutoff hn hN
  have hp : 0 ≤ Pressure.rate (P.N n) := by unfold Pressure.rate; positivity
  have ht : 0 ≤ second (pairsCount (P.N n)) := by
    have hm := Susceptibility.dimension (P.N n)
    have : 0 ≤ (pairsCount (P.N n):ℝ) - 1 := by linarith
    unfold second
    positivity
  rw [reading_eq _ h.cutoff hn,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  linarith

end ChargeLimit.Neutral
