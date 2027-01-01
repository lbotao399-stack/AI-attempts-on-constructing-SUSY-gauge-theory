import FieldApplication

/-!
# Response on every sufficiently large even side

The response budget of WideResponse is independent of the frequency
used in the capture argument. Retain precisely its size and trial
hypotheses. The physical box need not split into four equal subboxes.
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

open Module
open XuGap.MagneticGrid (Selection Fields)
open scoped Matrix.L2OpNorm
variable {s : Selection} {B C : ℝ} {U : Config n}

structure EvenTime (s : Selection) (B : ℝ) (n : ℕ) : Prop where
  even : Even n
  late : delay 0 s.ε < n
  orbit : timeForOrbit n
  reader : readers_norm.choose ≤ n
  bound : 32*(|2*B+s.D|+(response_taylor s.ε).choose) ≤ n*s.ε

omit [NeZero n] in
theorem EvenTime.cost (g : EvenTime s B n) : 2*|2*B+s.D|/s.ε ≤ n := by
  have c := (response_taylor s.ε).choose_spec.1
  apply (div_le_iff₀ s.shift.1).mpr
  linarith only [g.bound,c,abs_nonneg (2*B+s.D)]

omit [NeZero n] in
theorem EvenTime.eight (g : EvenTime s B n) : 8 ≤ n :=
  le_trans (by decide : 8 ≤ 32) g.orbit.1

theorem EvenTime.response (g : EvenTime s B n) (F : Op n) (k : ℕ)
    (cmp : XuGap.MagneticGrid.moved F s.ε k |2*B+s.D|) : responseBound F s.ε := by
  refine finite_response s.shift.1 (readers_norm.choose_spec n g.reader) ?_
  intro j
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have h := cmp (initial n j)
  rw [initial,unit_opposite,mul_one] at h
  have t := (response_taylor s.ε).choose_spec.2 n k j
  have r := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h t)
  refine (mul_le_mul_of_nonneg_left r hn.le).trans ?_
  rw [←add_mul,←mul_assoc,mul_comm (n:ℝ),mul_assoc,inv_pow,
    show (n:ℝ)*((n:ℝ)^2)⁻¹=(n:ℝ)⁻¹ by field_simp; ring,←div_eq_mul_inv,
    div_le_div_iff₀ hn (by norm_num)]
  linarith only [g.bound]

theorem even_onset (s : Selection) {ρ : ℝ} (a : narrow s ρ) :
    ∀ᶠ n : ℕ in atTop, Even n → EvenTime s (meshCost (chartPrice s) ρ n) n := by
  obtain ⟨L,y⟩ := orbit_time
  have g := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop readers_norm.choose,
    g.eventually (eventually_gt_atTop (delay 0 s.ε)),
    g.eventually (eventually_gt_atTop
      (64*(2*(fineCost*uniform_color.choose*chartPrice s)+s.D+
        (response_taylor s.ε).choose)/s.ε))] with n q d w b
  intro e
  refine ⟨e,w,y n q,d,?_⟩
  have z := (div_lt_iff₀ s.shift.1).mp b
  have a₀ := fine_nonneg
  have a₁ := uniform_color.choose_spec.1
  have a₂ := chart_positive s
  have a₃ := slope_positive
  have a₄ := a.1
  have a₅ := s.hD
  rw [mesh_split,abs_of_nonneg (by positivity)]
  linarith only [z,mul_le_mul_of_nonneg_right a.2.2 (Nat.cast_nonneg (α:=ℝ) n)]

end ExactContacts.Marked
