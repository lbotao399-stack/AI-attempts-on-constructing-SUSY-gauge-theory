import ChargeLimit.FourthStar

/-! The Haar and Wilson contributions to the full free gradient after the linear subtraction. -/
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

lemma barrier_unit (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) (i : I N) :
    |hessian barrier X Y (Chart.unit (idx N i))| ≤ 4 := by
  rw [barrier_second hx,Finset.sum_eq_single i.1]
  · rw [Chart.unit]
    split
    · next he =>
      rw [mul_one,abs_mul,abs_of_pos (sec_range (middle_bound hx _)).1]
      exact (mul_le_of_le_one_right (sec_range (middle_bound hx _)).1.le
        (middle_bound hy _)).trans (sec_range (middle_bound hx _)).2
    norm_num
  · intro e _ he
    have hn : idx N i ≠ mid e := fun hh => he (congrArg Prod.fst ((idx N).injective hh.symm))
    rw [Chart.unit,if_neg hn,mul_zero]
  simp

def columnFactor (M : ℝ) := 4320 + 864*M^2

lemma columnFactor_one (M : ℝ) : 1 ≤ columnFactor M := by
  unfold columnFactor
  linarith only [sq_nonneg M]

lemma Region.column (R : Region L r β) (m : TileBound M) (hy : ‖Y‖ ≤ 1)
    (hu : u ∈ closedBall 0 r) :
    (∑ i : I N, (β * deviation Y (Chart.unit (idx N i)) u +
      hessian barrier (embed N u) Y (Chart.unit (idx N i)))^2) ≤
        columnFactor M * β * budget β u := by
  have hb := R.beta
  have hv := small L (R.bound hu)
  have h₁ := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    (le_abs_self _).trans ((square_estimate (u:=deviation Y (Chart.unit (idx N i)) u)
      (barrier_unit hv hy i) β).trans
        (add_le_add (mul_le_mul_of_nonneg_left (R.uniform_star m hy hu i)
          (by positivity : 0 ≤ 2*β^2)) le_rfl))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,count,← area_sq] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (neighborhoods u) (by positivity : 0 ≤ 12*β^2*M^2)
  have hu' : 0 ≤ ∑ i, u i^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold columnFactor budget
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right R.cold (sq_nonneg (area N)),
    show 0 ≤ β * M^2 * area N^2 by positivity,
    show 0 ≤ β^2 * (∑ i, u i^2) by positivity]

end ChargeLimit.BoxLaw
