import ExactContacts.RadialAverage

/-!
# Replace pointwise determinant stability by an integral lower bound
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualU1AdjointAlgebraU01
variable {u v : SU2} {t : ℝ}
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1BlockShiftU01 XuGap.MagneticGrid
variable {n : ℕ} {U V : Config n} {z : ℂ} {δ r : ℝ}
open XuGap.ActualU1WilsonGapAlgebraU01 (WilsonFrame)
variable (W : WilsonFrame (Slot n))
open MeasureTheory Marked
attribute [local instance] linkProb

theorem transfer_price {a B : ℝ} (ha : 0 < a) (hb : 0 < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} [NeZero n] (W : WilsonFrame (Slot n)) {r : ℝ},
    Usable r → ‖slack W.H‖ ≤ 1023/1024 →
    ∀ G : Op n → ℂ, Differentiable ℂ G →
    (∀ D : Op n, ‖D‖ ≤ 897 → ‖G D‖ ≤ B^(n^4)) → a^(n^4) ≤ ‖G (initial W)‖ →
    ∀ (V : Config n) (f : Config n → ℝ), Continuous f → (∀ A, 0 ≤ f A) →
    ∀ L : ℝ, 0 < L →
    (∀ t ∈ Icc (1/4:ℝ) 1, ∀ U ∈ patch (1:Config n) r,
      L * ‖G (dirac W U t)‖ ≤ f (transport V t U)) →
    L * c^(n^4) * linkFraction r^(4*n^4) ≤ ∫ A in patch V (4*r), f A ∂linkMeasure n := by
  obtain ⟨c,l,w⟩ := analytic_average ha hb
  have z := distortion_positive
  refine ⟨c / distortion^4, by positivity, ?_⟩
  intro n _ W r p e G d b j V f k m L s h
  obtain ⟨t,i,g⟩ := w W p e G d.continuous d b j
  have q := norm_integral_le_of_norm_le
    (f:=fun U => (L:ℂ) * G (dirac W U t))
    (show Integrable (fun U => f (transport V t U)) ((linkMeasure n).restrict (patch 1 r))
      from (bounded_comp f k _ (transport_measurable _ _)).integrableOn)
    ((ae_restrict_mem (patch_measurable _ _)).mono fun U a => by
      rw [norm_mul,Complex.norm_of_nonneg s.le]
      exact h t i U a)
  rw [integral_const_mul,norm_mul,Complex.norm_of_nonneg s.le] at q
  have y := ((mul_le_mul_of_nonneg_left g s.le).trans q).trans (haar_transfer V k m i p.2.1 p.1)
  rw [div_pow,←mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀' (by positivity),mul_assoc]
  exact y

end ExactContacts.Radial
