import TargetThinSinglets.Reading
import TargetThinSinglets.Scale
import TargetThinSinglets.Reverse

/-! The calibrated label may depend on the cutoff. Its measured value already includes the actual volume power. -/

namespace TargetThinSinglets
noncomputable section
open Finset Filter MeasureTheory Paper TargetMassCoefficients
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {β' : ℕ → ℕ → ℝ} {m n : ℕ}
  {F : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ} {X : RawArray p K F}
variable {r : ℕ → Bool → ℂ}
def sample (X : RawArray p K F) (c : SU2 → ℝ) (β' : ℕ → ℕ → ℝ)
    {m : ℕ} (hp : 0 < p m) (r : ℕ → Bool → ℂ) (j n : ℕ) : ℂ :=
  X.value c β' m n (repeatWord X hp (r n) j)

theorem sample_eq (hc : IsCutoff c) (hp : 0 < p m)
    (hz : Blocks (F m n)) (hr : recovery (F m n) (r n)) (j : ℕ) :
    sample X c β' hp r j n =
      (volume (p m) (K m n) j : ℂ) * moments (K m n) (β' m n) c hc j := by
  rw [sample,reading X hc hp n hz hr,volume,moments,Complex.ofReal_pow,Complex.ofReal_pow]

theorem sample_slow (X : RawArray p K F) (hc : IsCutoff c) (hp : 0 < p m)
    (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    (hz : ∀ᶠ n in atTop, Blocks (F m n)) (hr : ∀ᶠ n in atTop, recovery (F m n) (r n))
    (j : ℕ) (h : ∀ i ≤ j, scalar c K β' m i) :
    slow (fun n => (K m n : ℝ)) (sample X c β' hp r j) := by
  refine replace ((complex_of_slow (volume_slow hk (p m) j)).mul (moment_slow hc hk j h)) ?_
  filter_upwards [hz,hr] with n hn hn'
  exact sample_eq hc hp hn hn' j

theorem moment_upper (hc : IsCutoff c) (hp : 0 < p m)
    (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    (hz : ∀ᶠ n in atTop, Blocks (F m n)) (hr : ∀ᶠ n in atTop, recovery (F m n) (r n))
    (j : ℕ) (h : upper (fun n => (K m n : ℝ)) (sample X c β' hp r j)) :
    upper (fun n => (K m n : ℝ)) (fun n => moments (K m n) (β' m n) c hc j) := by
  refine (h.mul (inverse_slow hk (p m) j) (fun _ => inv_nonneg.mpr (volume_pos hp _ _).le)).mono ?_
  filter_upwards [hz,hr] with n hn hn'
  rw [sample_eq hc hp hn hn',Complex.ofReal_inv,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (volume_pos hp (K m n) j).ne')]

end
end TargetThinSinglets

#print axioms TargetThinSinglets.sample
#print axioms TargetThinSinglets.sample_eq
#print axioms TargetThinSinglets.sample_slow
#print axioms TargetThinSinglets.moment_upper
