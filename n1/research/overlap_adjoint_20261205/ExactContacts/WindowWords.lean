import ExactContacts.WordFloor
import ExactContacts.RunningShell

/-!
# Comparison of every absolute word on a retained set with the full cutoff integral
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

open PairedWords BoundaryWords SeaDisk LinkVolume

def kept (β : ℝ) (s : Set (Config n)) (w : List (Slot n)) :=
  ∫ U in sᶜ, insertion β w U ∂linkMeasure n

theorem kept_le (β : ℝ) (s : Set (Config n)) (w : List (Slot n)) :
    kept β s w ≤ SeaDisk.total β w :=
  setIntegral_le_integral (insertion_integrable β w) (.of_forall fun _ => norm_nonneg _)

theorem kept_back (b : Geometry) (g : 0 ≤ β) (w : List (Slot b.n)) (s : Set (Config b.n))
    (e : MeasurableSet s)
    (p : (∫ U in s, insertion β w U ∂linkMeasure b.n) ≤ ‖denominator (n:=b.n) β 0‖)
    {R : ℝ} (h : 2 ≤ R) (k : ℕ)
    (a : kept β s w / ‖denominator (n:=b.n) β 0‖ ≤ (R^k)^w.length) :
    SeaDisk.total β w / ‖denominator (n:=b.n) β 0‖ ≤ (R^(k+1))^w.length := by
  have y : 0 < ‖denominator (n:=b.n) β 0‖ := Curvature.positive b false g
  by_cases l : w = []
  · rw [l,total_empty b.even,div_self y.ne',List.length_nil,pow_zero]
  have j : 1 ≤ R := by linarith
  have u : 1 ≤ (R^k)^w.length := one_le_pow₀ (one_le_pow₀ j)
  have r : 2 ≤ R^w.length := h.trans (le_self_pow₀ j (List.length_pos_iff.mpr l).ne')
  have t : SeaDisk.total β w = (∫ U in s, insertion β w U ∂linkMeasure b.n) + kept β s w :=
    (integral_add_compl e (insertion_integrable β w)).symm
  rw [t,add_div,pow_succ,mul_pow]
  refine (add_le_add ((div_le_one y).mpr p) a).trans ?_
  exact (show 1 + (R^k)^w.length ≤ (R^k)^w.length * 2 by linarith only [u]).trans
    (mul_le_mul_of_nonneg_left r (zero_le_one.trans u))

theorem trajectory_size (tr : Trajectory) (i K : ℕ) :
    ∀ᶠ N in atTop, K ≤ tr.size i N := by
  filter_upwards [(Curvature.running tr i).eventually_ge_atTop ((K:ℝ)^2),
    coupling_window tr i] with N h j
  exact Nat.cast_le (α:=ℝ) |>.mp ((sq_le_sq₀ (by positivity) (by positivity)).mp (h.trans j))

end ExactContacts.Fluctuation
