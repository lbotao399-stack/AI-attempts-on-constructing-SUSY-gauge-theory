import ChargeLimit.SealSetup

/-! Diameter and cardinality bounds for weighted rows of the physical coarse matrix. -/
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
variable {k n : ℕ}

lemma diameter (x y : Index N) : (steps x y:ℝ) ≤ 2 * N.val := by
  have h := LocalResponse.steps_le (LocalResponse.reach x y)
  rw [PNat.mul_coe,show (2:ℕ+).val = 2 from rfl,mul_comm] at h
  exact_mod_cast h

lemma coarse_count (N : ℕ+) : (Fintype.card (Coarse N):ℝ) = 12 * N.val^4 := by
  simp only [LocalResponse.Coarse,Haar.Edge,Fintype.card_prod,
    TreeHaar.card_sites,Fintype.card_fin]
  push_cast
  ring

theorem crude_row {F : Coarse N → ℝ}
    (h : ∀ e, |F e| * (N.val:ℝ)^(4+k) ≤ 1) (d : Coarse N) :
    ∑ e, (steps (cross N d) (cross N e):ℝ)^k * |F e| ≤ 12 * 2^k := by
  have hn : 0 < (N.val:ℝ) := by exact_mod_cast N.pos
  apply (mul_le_mul_iff_left₀ (pow_pos hn 4)).mp
  rw [Finset.sum_mul]
  have hh (e : Coarse N) :
      (steps (cross N d) (cross N e):ℝ)^k * |F e| * (N.val:ℝ)^4 ≤ 2^k := by
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (diameter _ _) k) (abs_nonneg _)) (by positivity))
    rw [mul_pow]
    have hu := mul_le_mul_of_nonneg_left (h e) (by positivity : (0:ℝ) ≤ 2^k)
    rw [pow_add] at hu
    linarith only [hu]
  refine (Finset.sum_le_sum (fun e _ => hh e)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,coarse_count]
  ring

end ChargeLimit.BoxLaw
