import ChargeLimit.FourthResidual

/-! A pointwise bound for a full column of the difference of Wilson Hessians, from local incidence. -/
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
open Brascamp.Mesh (measurable_domain mean_mono mean_scale mean_const)
open Laplace.Probe (residual residual_smooth residual_vanishes)
variable {m : ℕ}

lemma neighborhoods (u : Flat N) :
    (∑ i, neighborhood i u) ≤ 72 * ∑ i, u i^2 := by
  have he (i : I N) : neighborhood i u =
      ∑ p ∈ faces N, if i ∈ FreeHessian.touched p then ‖visible p u‖^2 else 0 := by
    rw [← Finset.sum_filter]
    have hs : (faces N).filter (fun p => i ∈ FreeHessian.touched p) = stars i := by
      ext p
      rw [Finset.mem_filter]
      exact ⟨fun h => (FreeHessian.active h.1).mpr h.2,fun h =>
        ⟨Force.on_face h,(FreeHessian.active (Force.on_face h)).mp h⟩⟩
    rw [hs,neighborhood]
  simp_rw [he]
  rw [Finset.sum_comm]
  have h := mul_le_mul_of_nonneg_left (visible_sum u) (show (0:ℝ) ≤ 12 by norm_num)
  rw [← mul_assoc,show (12:ℝ)*6=72 by norm_num,Finset.mul_sum] at h
  refine le_trans ?_ h
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,
    nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast FreeHessian.touched_card p) (sq_nonneg _)

lemma uniform_face (m : TileBound M) (hy : ‖Y‖ ≤ 1)
    (hu : ‖visible f u‖ ≤ 1) (i : I N) :
    |localChange f (read f Y) (read f (Chart.unit (idx N i))) u| ≤ M * ‖visible f u‖ := by
  have hm := m.pos
  have ha := (Chart.read_le f Y).trans hy
  have hb := (Chart.read_le f _).trans (Chart.unit_norm (idx N i))
  have hc := mul_le_of_le_one_right (show 0 ≤ M * ‖visible f u‖ by positivity) ha
  exact (m.change hu _ _).trans
    ((mul_le_of_le_one_right (by positivity) hb).trans hc)

theorem Region.uniform_star (R : Region L r β) (m : TileBound M)
    (hy : ‖Y‖ ≤ 1) (hu : u ∈ closedBall 0 r) (i : I N) :
    deviation Y (Chart.unit (idx N i)) u ^ 2 ≤ 6 * M^2 * neighborhood i u := by
  let G := fun f => localChange f (read f Y) (read f (Chart.unit (idx N i))) u
  have hh : (∑ f ∈ stars i, G f)^2 ≤ ((stars i).card:ℝ) * ∑ f ∈ stars i, (G f)^2 :=
    sq_sum_le_card_mul_sum_sq
  rw [FreeHessian.stars_six,Nat.cast_ofNat] at hh
  rw [star_sum,neighborhood,mul_assoc]
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun f _ => ?_
  rw [← sq_abs,← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (uniform_face m hy (R.visible_small hu f) i) _

end ChargeLimit.BoxLaw
