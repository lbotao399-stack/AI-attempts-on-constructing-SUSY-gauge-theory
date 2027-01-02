import ExactContacts.RotatedGauge
import ExactContacts.FiniteMean
import ExactContacts.ThermalMean

/-!
# Uniform volume price under the massless determinant on A
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

open Curvature
attribute [local instance] Radial.linkProb

theorem envelope_ratio :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ b : Geometry, ∀ β : ℝ, 0 ≤ β → β ≤ (b.n:ℝ)^2 →
      (∫ U, envelope β (Real.sqrt (β+1)) U ∂linkMeasure b.n) ≤
        C^(b.n^4) * mass false b.n β := by
  obtain ⟨c,h,y⟩ := Radial.ap_floor
  refine ⟨max 1 (overhead/c),le_max_left _ _,?_⟩
  intro b β g k
  have a := y b β (Real.sqrt (β+1)) g (Real.one_le_sqrt.mpr (by linarith))
    (by rw [Real.sq_sqrt (by positivity)]; linarith)
  rw [mul_right_comm] at a
  have p := zero_le_one.trans overhead_pos
  refine (Radial.compare_price h p (envelope_mass g k) a).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _)
    (positive b false g).le

omit [NeZero n] in
theorem avg_integral {ι : Type} [Fintype ι] (F : ι → Config n → ℝ) (w : ∀ i, Continuous (F i)) :
    (∫ U, avg (fun i => F i U) ∂linkMeasure n) = avg (fun i => ∫ U, F i U ∂linkMeasure n) := by
  unfold avg
  rw [integral_div,integral_finset_sum]
  exact fun i _ => (w i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem avg_constant {ι : Type} [Fintype ι] (c : ℝ) (F : ι → ℝ) :
    avg (fun i => c * F i) = c * avg F := by
  rw [avg,avg,←Finset.mul_sum,mul_div_assoc]

omit [NeZero n] in
theorem avg_continuous {ι : Type} [Fintype ι] (F : ι → Config n → ℝ) (w : ∀ i, Continuous (F i)) :
    Continuous (fun U => avg (fun i => F i U)) :=
  (continuous_finset_sum _ fun i _ => w i).div_const _

end ExactContacts.Fluctuation
