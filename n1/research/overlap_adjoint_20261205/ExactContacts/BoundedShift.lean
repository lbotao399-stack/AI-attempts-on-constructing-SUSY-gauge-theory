import ExactContacts.CommonCost

/-!
# Every bounded multiple of the coupling divided by the volume
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

attribute [local instance] linkProb
namespace TiltLaw

variable {P : Bool} (l : TiltLaw n P) {x y h : ℝ}

open scoped ComplexOrder
variable {Q : Programme} {X : Auxiliary Q} {f g : GoT.Test} {i N : ℕ}

theorem weighted_logs {a b r : ℝ} (p : 0 < a) (q : 0 < b)
    (h : |Real.log a - Real.log b| ≤ r) :
    b ≤ Real.exp r * a ∧ a ≤ Real.exp r * b := by
  rw [abs_sub_le_iff] at h
  rw [←Real.log_le_log_iff q (mul_pos (Real.exp_pos _) p),
    ←Real.log_le_log_iff p (mul_pos (Real.exp_pos _) q),
    Real.log_mul (Real.exp_pos _).ne' p.ne',Real.log_mul (Real.exp_pos _).ne' q.ne',
    Real.log_exp]
  constructor <;> linarith only [h.1,h.2]

theorem shift_range {K : ℝ} (p : 0 < β) (d : 2*K ≤ (n:ℝ)^4)
    (e : |t| * (n:ℝ)^4 ≤ K*β) : -(β/2) ≤ t := by
  have s : |t| ≤ β/2 := by
    have u : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
    apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)^4 by positivity)
    linarith only [e,mul_le_mul_of_nonneg_right d p.le]
  exact (abs_le.mp s).1

theorem bounded_shift (K : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Q : Programme} {X : Auxiliary Q} {f g : GoT.Test},
    Marked.Profiles X.d f g → ∀ i, 2*X.d ≤ Q.tr.side i → ∀ᶠ N in atTop,
    ∀ t : ℝ, |t| * (X.size N:ℝ)^4 ≤ K*Q.tr.β i N →
      ‖X.pair i N f g‖ ≤ B * (magneticPair X i N f g (Q.tr.β i N+(t:ℂ))).re ∧
      (magneticPair X i N f g (Q.tr.β i N+(t:ℂ))).re ≤ B * ‖X.pair i N f g‖ := by
  obtain ⟨C,c,s⟩ := common_cost
  refine ⟨Real.exp (2*Real.log C*K),Real.exp_pos _,?_⟩
  intro Q X f g v i b
  by_cases z : f = 0 ∨ g = 0
  · refine .of_forall fun N t _ => ?_
    rw [←original_source v b,magnetic_zero z,magnetic_zero z]
    simp
  push_neg at z
  have d : Tendsto (fun N => (X.size N:ℝ)^4) atTop atTop := by
    simpa only [Function.comp_def,Nat.cast_pow] using
      (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (volume_tends X)
  filter_upwards [s v z.1 z.2 i b,d.eventually_ge_atTop (2*K)] with N h m
  intro t y
  have a := shift_range h.1 m y
  have j : 0 < Q.tr.β i N + t := by linarith only [a,h.1]
  apply weighted_logs
  · rw [real_shift v h.2.1,Complex.ofReal_re]
    exact realPair_positive _ j.le
  · rw [realPair_eq v h.2.1 b,Complex.norm_of_nonneg (realPair_positive v h.1.le).le]
    exact realPair_positive _ h.1.le
  apply le_of_mul_le_mul_left _ h.1
  apply (logarithmic_move v b h.1 h.2.1 (zero_lt_one.trans c) h.2.2.1 h.2.2.2 a).trans
  exact (mul_le_mul_of_nonneg_left y (mul_nonneg (by norm_num) (Real.log_pos c).le)).trans_eq
    (by ring)

end TiltLaw

end ExactContacts.Curvature
