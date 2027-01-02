import ExactContacts.ProductLaw
import ExactContacts.LogWords

/-!
# The same event is negligible for every source word including saturated words
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

open Curvature LatticeDag.Exchange LatticeDag.Compact SeaDisk BoundaryWords
open XuGap.OriginalMeasure

def insertion (β : ℝ) (w : List (Slot n)) (U : Config n) :=
  ‖(gaugeDensity β U : ℂ) * berezin U 0 (mon w)‖

theorem insertion_integrable (β : ℝ) (w : List (Slot n)) :
    Integrable (insertion β w) (linkMeasure n) :=
  (good_integrable β 0 (good_const (mon w))).norm

theorem insertion_bare (e : Even n) (β : ℝ) (w : List (Slot n)) (U : Config n) :
    insertion β w U ≤ bare false β U := by
  by_cases h : gaugeDensity β U = 0
  · simp [insertion,Curvature.bare,h]
  have t : berezin U 0 (mon w) = berezinOf (charge*overlap U) (mon w) :=
    on_original (fun _ => mon w) U
  have u := measured_sharp e h zero_lt_one le_rfl w
  rw [LinkVolume.unit_vacuum e h,Real.sqrt_one,inv_one,one_pow,one_mul] at u
  rw [insertion,norm_mul,Complex.norm_of_nonneg (XuGap.OriginalMeasure.density_nonneg β U),t]
  exact mul_le_of_le_one_right (XuGap.OriginalMeasure.density_nonneg _ _) u

theorem words_rejected {m : ℕ} {q L r : ℝ} {F : Site n → Config n → ℂ}
    {x : Site n} (e : Even n) (a : product_test d m q 2 L n β (mass false n β))
    (y : 0 < r) (h : localFamily d m β r x F) (w : List (Slot n)) :
    (∫ U in thin false F r L, insertion β w U ∂linkMeasure n) ≤
      q^(n^4)*‖denominator (n:=n) β 0‖ := by
  apply a r y x F h false _ (insertion_integrable β w)
  exact fun U => (insertion_bare e β w U).trans
    (le_mul_of_one_le_left (bare_nonneg _ _ _) (one_le_pow₀ (by norm_num)))

end ExactContacts.Fluctuation
