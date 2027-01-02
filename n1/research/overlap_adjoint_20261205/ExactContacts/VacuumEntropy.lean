import ExactContacts.TreeFloors
import ExactContacts.HaarPacking

/-!
# A vacuum lower bound uniform for couplings up to a quadratic ceiling
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

variable {M : ℕ} {B β : ℝ}

theorem vacuum_gauge (h : β ≤ B*(n:ℝ)^2) :
    Real.exp β^(6*n^4) * (Real.exp (-(8*B*(M:ℝ)⁻¹^2))*capPrice)^(6*n^4) ≤
      gaugeFloor n β (0+4*(M:ℝ)⁻¹*n) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  rw [gaugeFloor,←mul_pow,←mul_assoc,←Real.exp_add]
  refine pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le cap_positive.le)
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) cap_positive.le) _
  have e := mul_le_mul_of_nonneg_right h
    (sq_nonneg ((0+4*(M:ℝ)⁻¹*n)*(n:ℝ)⁻¹^2))
  rw [show B * (n:ℝ)^2 * ((0+4*(M:ℝ)⁻¹*n)*(n:ℝ)⁻¹^2)^2 =
    16*B*(M:ℝ)⁻¹^2 by
      rw [mul_assoc,←mul_pow,show (n:ℝ)*((0+4*(M:ℝ)⁻¹*n)*(n:ℝ)⁻¹^2) = 4*(M:ℝ)⁻¹ by
        rw [zero_add,mul_assoc (4*(M:ℝ)⁻¹),sq,←mul_assoc (n:ℝ) (n:ℝ)⁻¹,mul_inv_cancel₀ hn.ne',one_mul,
          mul_left_comm,mul_inv_cancel₀ hn.ne',mul_one]]
      ring] at e
  linarith only [e]

theorem vacuum_entropy (B : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ d : ℝ, 0 < d ∧ ∃ L : ℕ, ∀ b : Geometry, L ≤ b.n →
      ∀ β : ℝ, 0 ≤ β → β ≤ B*(b.n:ℝ)^2 →
      Real.exp β^(6*b.n^4) * (c*(b.n:ℝ)⁻¹^3) * (d*(b.n:ℝ)⁻¹^9)^(b.n^4) ≤
        (Magnetic.vacuum b.n β 0).re := by
  obtain ⟨p⟩ := patch_choice
  obtain ⟨M,m,h⟩ := narrow_exists p.s
  obtain ⟨L₀,w⟩ := flat_after h
  obtain ⟨L₁,t⟩ := small_lift (M:ℝ)⁻¹ 0
  let c := (1/5832:ℝ)*(M:ℝ)⁻¹^3
  let A := Real.exp (-(8*B*(M:ℝ)⁻¹^2))*capPrice
  let D := (2*(2*pointCost vacuumD))⁻¹
  have u : 0 < c := by unfold c; positivity
  have v : 0 < A := mul_pos (Real.exp_pos _) cap_positive
  have z : 0 < D := by
    have := pointCost_pos vacuumD_pos.le
    unfold D
    positivity
  refine ⟨c,u,c^3*A^6*D^6,by positivity,max L₀ L₁,fun b a β q s => ?_⟩
  refine le_trans ?_ (tree_empty b q h.1 (t _ (by omega)) (w _ (by omega)))
  refine le_trans ?_ (mul_le_mul
    (pow_le_pow_left₀ (by positivity : 0 ≤ c*(b.n:ℝ)⁻¹^3) (inverse_lower m) _)
    (mul_le_mul_of_nonneg_right (vacuum_gauge (M:=M) s) (empty_floor_pos _).le)
    (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg v.le _)) (empty_floor_pos _).le)
    (pow_nonneg (link_nonneg _) _))
  change _ ≤ (c*(b.n:ℝ)⁻¹^3)^(3*b.n^4+1) *
    (Real.exp β^(6*b.n^4) * A^(6*b.n^4) * D^(6*b.n^4))
  rw [pow_succ,pow_mul,pow_mul,pow_mul,pow_mul]
  simp only [mul_pow,←pow_mul]
  exact le_of_eq (by ring)

end ExactContacts.Marked
