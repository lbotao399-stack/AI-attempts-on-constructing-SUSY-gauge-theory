import XuGap.Sprint07WeightedHistory
import XuGap.Sprint07ComposePaths

/-!
Entry point for the measured observer. Keep the original accumulated
log-wave W and spacing ratio b, even for a non-injective observer.
-/

noncomputable section
namespace XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01

def wave (b W : ℝ) : ℝ := Real.exp (W / 2) / Real.sqrt b

theorem wave_sq (b W : ℝ) (hb : 0 < b) : (wave b W)^2 = Real.exp W / b := by
  rw [wave, div_pow, Real.sq_sqrt hb.le, pow_two, ← Real.exp_add, add_halves]

theorem wave_mul (c b V W : ℝ) (hc : 0 < c) :
    wave (c * b) (V + W) = wave c V * wave b W := by
  unfold wave
  rw [add_div, Real.exp_add, Real.sqrt_mul hc.le, div_mul_div_comm]

variable {n m k : ℕ} {A C : Type*} [Fintype A] [Fintype C]
  (p : Site m → Site n × A → ℝ)
  (T : Site m → Site n × A → Fibre →ₗᵢ[ℂ] Fibre)

/-- A complete measured path record in original field units. -/
def measured (b W : ℝ) := retained p T b (wave b W)

theorem measured_comp (r : Site k → Site m × C → ℝ)
    (R : Site k → Site m × C → Fibre →ₗᵢ[ℂ] Fibre)
    (b c W V : ℝ) (hc : 0 < c) :
    measured (jointWeight p r) (jointTransport T R) (c * b) (V + W) =
      (measured r R c V).comp (measured p T b W) := by
  unfold measured
  rw [wave_mul c b V W hc, joint_retained]

/-- End-to-end fixed-threshold certificate. The input budget involves
only low-through-buffer interpolation, intermediate projected amplitudes
and the true wave-weighted output norm. -/
theorem physical_window [NeZero n] (U : Config n)
    (b W q τ μ ρ : ℝ) (hb : 0 < b) (hτ : τ ≤ μ) (hρ : μ < ρ)
    (hp : ∀ r a, 0 ≤ p r a) (hr : ∀ r, ∑ a, p r a = 1)
    (hc : ∀ t, b^4 * (∑ r, ∑ o, p r (t, o)) = 1)
    (h : ∀ w, ∃ y,
      let z := observed U (measured p T b W) q y
      let e := activeEnergy (energy U) q τ
      Matches (basis U) e τ μ w z ∧
      Real.exp W / b * ‖y‖^2 + window (basis U) e τ μ ρ z ≤
        (ρ - τ) * ‖w‖^2 + credit e τ w) :
    ∀ u, mask U q u = u → normalized (measured p T b W) u = 0 →
      τ * ‖u‖^2 ≤ ‖dirac U u‖^2 := by
  apply path_window U q τ p T b (wave b W) μ ρ hτ hρ hp hr hc
  rw [wave_sq b W hb]
  exact h

end XuGap.Sprint07.Actual

#print axioms XuGap.Sprint07.Actual.wave
#print axioms XuGap.Sprint07.Actual.wave_sq
#print axioms XuGap.Sprint07.Actual.wave_mul
#print axioms XuGap.Sprint07.Actual.measured
#print axioms XuGap.Sprint07.Actual.measured_comp
#print axioms XuGap.Sprint07.Actual.physical_window
