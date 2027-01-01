import ChargeLimit.HarvestScale

/-! Separation of the inverse-coupling and volume losses in the tail estimate. -/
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

lemma absorb (A : ℝ) (m k : ℕ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ+} {β : ℝ}, Band C N β →
      1 ≤ β ∧ A * β^m * (N.val:ℝ)^k * Real.exp (-a*β) ≤ 1 := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m:ℝ)
    (a/2) (half_pos ha)).const_mul A
  simp only [Real.rpow_natCast,mul_zero] at ht
  obtain ⟨B,hB⟩ := eventually_atTop.1 (ht.eventually (ge_mem_nhds zero_lt_one))
  obtain ⟨C,hC,h⟩ := band_scale (max 1 B) (half_pos ha) k
  refine ⟨C,hC,?_⟩
  intro N β hb
  obtain ⟨h1,h2⟩ := h hb
  obtain ⟨h3,h4⟩ := max_le_iff.mp h1
  have he := period_exp hb h2
  have hq : 0 ≤ (N.val:ℝ)^k * Real.exp (-(a/2)*β) := by positivity
  refine ⟨h3,le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right (hB β h4) hq).trans
    ((one_mul _).le.trans he))⟩
  rw [show -a*β = -(a/2)*β + -(a/2)*β by ring,Real.exp_add]
  ring

lemma risk_band (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ+} {β : ℝ}, Band C N β →
      1 ≤ β ∧ risk N β a ≤ 1/2 := by
  obtain ⟨C,hC,h⟩ := absorb 540 0 4 (show 0 < a^2/2048 by positivity)
  refine ⟨C,hC,?_⟩
  intro N β hb
  refine ⟨(h hb).1,?_⟩
  unfold risk
  linarith only [(h hb).2]

end ChargeLimit.BoxLaw
