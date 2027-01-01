import ExactContacts.SwitchAnalytic
import ExactContacts.VacuumEntropy

/-!
# Gauge floor on the real transport of a curved reference
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GaugeMass
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open MeasureTheory XuGap.MagneticGrid Marked
variable {R β : ℝ} {u : SU2}
open LatticeMove (plaq)
open XuGap.ActualU1WilsonFrameU01 (advancePerm)
attribute [local instance] linkProb
variable {n : ℕ} [NeZero n] {l j : Link n} {s : Finset (Link n)}
open LatticeGap
variable {K : ℝ}
variable {U V : Config n} {r ρ a c L : ℝ}

omit [NeZero n] in
theorem transport_patch (V : Config n) (p : Usable r) (a : U ∈ patch 1 r)
    {t : ℝ} (i : t ∈ Icc (1/4:ℝ) 1) : transport V t U ∈ patch V (4*r) := by
  refine (patch_mem _ _ _).mpr fun l => ?_
  have b := patch_unit a l
  have k := move_distance i (b.le.trans p.2.1)
  rw [transport,←show ‖fundamental (move (U l) t) - fundamental (1:SU2)‖ =
    ‖fundamental (move (U l) t * V l) - fundamental (V l)‖ by
      simpa only [one_mul] using (chord_right (V l) (move (U l) t) 1).symm,norm_sub_rev]
  change ‖1-fundamental (move (U l) t)‖ < _
  linarith only [k,b,p.1]

theorem large_chart (C : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C*(n:ℝ)⁻¹^2 ≤ 1/1920 := by
  obtain ⟨N,h⟩ := small_lift 0 (2*C)
  exact ⟨N, fun n t => by linarith only [h n t]⟩

theorem expanded_price (y : 1 ≤ R) (a : R ≤ 2*(n:ℝ)^2) (p : 0 ≤ K) :
    R*(K*(n:ℝ)⁻¹^2 + 16*(ρ/R)) ≤ 2*K+16*ρ := by
  have q := zero_lt_one.trans_le y
  have w := mul_le_mul_of_nonneg_right a (show 0 ≤ K*(n:ℝ)⁻¹^2 by positivity)
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos _
  rw [mul_add,mul_left_comm R 16,mul_div_cancel₀ _ q.ne']
  exact add_le_add (w.trans_eq (by field_simp; ring)) le_rfl

theorem lift_chord (n : ℕ) [NeZero n] (C r : ℝ) :
    (C+4*(4*r*n)*n)*(n:ℝ)⁻¹^2 = C*(n:ℝ)⁻¹^2+16*r := by
  have h : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos _
  field_simp
  ring

end ExactContacts.Radial
