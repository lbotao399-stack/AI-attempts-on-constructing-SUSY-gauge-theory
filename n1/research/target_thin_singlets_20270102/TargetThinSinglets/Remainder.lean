import TargetThinSinglets.Separated
import TargetThinSinglets.SameGrid

/-! One real upper estimate for a whole signed sum. No absolute values within a patch tuple. -/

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
variable {d h : ℝ} {j : ℕ}
def remainder (X : RawArray p K F) (c : SU2 → ℝ) (β' : ℕ → ℕ → ℝ)
    {m : ℕ} (hp : 0 < p m) (hh : 0 < h) (r : ℕ → Bool → ℂ) (j : ℕ) :=
  part X c β' hp hh r j (fun v => ¬ apart v)

theorem rem_iff (hc : IsCutoff c) (hp : 0 < p m) (hh : 0 < h)
    (hb : X.Bounded c β') (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    (hz : ∀ᶠ n in atTop, Blocks (F m n)) (hr : ∀ᶠ n in atTop, recovery (F m n) (r n))
    (hv : ∀ u, slow (fun n => (K m n : ℝ)) (fun n => r n u)) (j : ℕ) :
    upper (fun n => (K m n : ℝ)) (sample X c β' hp r j) ↔
      upper (fun n => (K m n : ℝ)) (remainder X c β' hp hh r j) := by
  have s := slow_far hp hh hb hk hv j
  constructor
  · intro a
    refine (a.sub hk s).mono ?_
    filter_upwards [hz,hr] with n hn hn'
    rw [split_sample X hc hp hh hn hn' j,add_sub_cancel_left]
    exact le_rfl
  · intro a
    refine ((upper_of s).add a hk).mono ?_
    filter_upwards [hz,hr] with n hn hn'
    rw [split_sample X hc hp hh hn hn' j]
    exact le_rfl

theorem rem_short (X : RawArray p K F) (hp : 0 < p m) (hh : 0 < h)
    (hj : j < 2) (n : ℕ) : remainder X c β' hp hh r j n = 0 := by
  classical
  unfold remainder part
  rw [Finset.sum_filter]
  refine sum_eq_zero fun v _ => ?_
  exact if_neg (not_not.mpr (show apart v from fun i k h => by omega))

end
end TargetThinSinglets

#print axioms TargetThinSinglets.remainder
#print axioms TargetThinSinglets.rem_iff
#print axioms TargetThinSinglets.rem_short
