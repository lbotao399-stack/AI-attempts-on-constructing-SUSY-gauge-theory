import ChargeLimit.FringeSize

/-! Logarithmic coupling windows absorb arbitrary fixed powers of the period and of the inverse coupling. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

open Chart (Index Bounds hessian action here read slot line)
open FreeHessian (I idx)
open LocalResponse (steps Damped Core Coarse cross lift)
open Force (Face faces visits)
open Brascamp.Mesh (Lower Potential Regular Smooth mean covariance cost Centered)
variable {N : ℕ+} {c : SU2 → ℝ} {β r a b t s κ p q K M : ℝ}
variable {i j : I N} {x y z : Index N} {X Y Z : Chart.Field N} {f : Face N}
variable {u v w : Flat N} {W : Chart.Field N} {δ : ℝ}
variable {L : Bounds c} {F G : Flat N → ℝ} {C : ℝ}
open Chart (Box)
open FreeHessian (readL)
open Laplace.Probe (diff)
open FreeHessian (stars)
open Brascamp.Mesh (partialAt)
variable {d e : Coarse N}
variable {c' : SU2 → ℝ} {T : Setup c'} {η : ℝ}
open Brascamp.Mesh (domain density total moment)
open Laplace.Probe (turns Spins)
variable {P Q : Chart.Field N → ℝ}
open Laplace.Probe (Jet)
variable {B D : ℝ}
variable {j₀ k : ℕ}

structure Band (C : ℝ) (N : ℕ+) (β : ℝ) : Prop where
  period : 2 ≤ N.val
  lower : C * Real.log N.val ≤ β

lemma Band.two (h : Band C N β) : (2:ℝ) ≤ N.val := by exact_mod_cast h.period

lemma Band.log (h : Band C N β) : Real.log 2 ≤ Real.log N.val :=
  Real.log_le_log (by norm_num) h.two

lemma Band.log_pos (h : Band C N β) : 0 < Real.log N.val :=
  (Real.log_pos (by norm_num : (1:ℝ) < 2)).trans_le h.log

lemma Band.mono (h : Band C N β) (hs : B ≤ C) : Band B N β :=
  ⟨h.period,(mul_le_mul_of_nonneg_right hs h.log_pos.le).trans h.lower⟩

lemma band_scale (B : ℝ) (ha : 0 < a) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ+} {β : ℝ}, Band C N β →
      B ≤ β ∧ (k:ℝ) * Real.log N.val ≤ a * β := by
  let C := max 1 (max (B / Real.log 2) (k / a))
  have hp : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C,hp,?_⟩
  intro N β h
  obtain ⟨h1,h2⟩ := max_le_iff.mp
    (show max (B / Real.log 2) (k / a) ≤ C from le_max_right _ _)
  refine ⟨((div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp h1).trans
    ((mul_le_mul_of_nonneg_left h.log hp.le).trans h.lower),?_⟩
  have hh := (h.mono h2).lower
  rw [div_mul_eq_mul_div] at hh
  exact (div_le_iff₀' ha).mp hh

lemma period_exp (h : Band C N β) (hk : k * Real.log N.val ≤ a * β) :
    (N.val:ℝ)^k * Real.exp (-a*β) ≤ 1 := by
  have hx : 0 < (N.val:ℝ) := (by norm_num : (0:ℝ)<2).trans_le h.two
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _),
    ← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
  exact hk

end ChargeLimit.BoxLaw
