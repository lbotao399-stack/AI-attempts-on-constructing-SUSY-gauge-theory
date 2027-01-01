import ChargeLimit.FourthHaar
import ChargeLimit.FourthResidual

/-! An action with its value and first fluctuation removed. Uniform estimates relative to the scaled radial square. -/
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

def phase (β : ℝ) (u : Flat N) (X : Chart.Field N) :=
  β * excess u X + haarCost (X + embed N u)

lemma phase_smooth (β : ℝ) (u : Flat N) : ContDiff ℝ ∞ (phase β u) :=
  (contDiff_const.mul (excess_smooth u)).add
    ((haarCost_smooth N).comp (contDiff_id.add contDiff_const))

lemma phase_joint (N : ℕ+) (β : ℝ) :
    ContDiff ℝ ∞ (fun p : Chart.Field N × Flat N => phase β p.2 p.1) := by
  have h := smooth_wilson N
  have he : ContDiff ℝ ∞ (fun p : Chart.Field N × Flat N => embed N p.2) :=
    (embed N).contDiff.comp contDiff_snd
  have hs := contDiff_fst.add he
  exact (contDiff_const.mul (((h.comp hs).sub (h.comp contDiff_fst)).sub
    (((diff h).comp contDiff_fst).clm_apply he))).add ((haarCost_smooth N).comp hs)

structure PhaseBound (M : ℝ) : Prop where
  one : 1 ≤ M
  through : ∀ {N : ℕ+} {u : Flat N} {X : Chart.Field N} {β : ℝ},
    0 ≤ β → ‖X‖ ≤ 1 → ‖u‖ ≤ 1 → Through 4 (phase β u) X (M * budget β u) 1

lemma PhaseBound.pos (h : PhaseBound M) : 0 < M := zero_lt_one.trans_le h.one

theorem phase_bound : ∃ M : ℝ, PhaseBound M := by
  obtain ⟨A,hA,ha⟩ := excess_bound 4
  obtain ⟨B,hB,hb⟩ := haar_bound 4
  let M := max A B
  refine ⟨M,hA.trans (le_max_left _ _),?_⟩
  intro N u X β hβ hx hu
  have hs := ((ha hx hu).scale β).add (hb hx hu)
  rw [abs_of_nonneg hβ] at hs
  refine hs.mono ?_ le_rfl
  rw [budget,mul_add,add_comm (M*_)]
  have hu' : 0 ≤ ∑ i, u i^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hβ hu')

lemma PhaseBound.first (h : PhaseBound M) (hb : 0 ≤ β)
    (hu : ‖u‖ ≤ 1) (hy : ‖Y‖ ≤ 1) :
    |fderiv ℝ (phase β u) 0 Y| ≤ M * budget β u := by
  have hh := h.through hb (by simp : ‖(0:Chart.Field N)‖ ≤ 1) hu
  exact (hh.first Y).trans (mul_le_of_le_one_right hh.a hy)

end ChargeLimit.BoxLaw
