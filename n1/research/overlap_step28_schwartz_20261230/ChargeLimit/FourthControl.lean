import ChargeLimit.FourthDerivative
import ChargeLimit.FourthColumn

/-! Instantiation of the abstract exponential estimates for the centered Wilson–Haar variation. -/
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

lemma Fit.lt_one (J : Fit η r) : r < 1 := by linarith only [J.twice,J.pos,J.W.small]

structure Scores (K : ℝ) : Prop where
  phase : PhaseBound K
  controlled : ∀ {N : ℕ+} {u : SU2 → ℝ} {L : Bounds u} {r β : ℝ} {Y : Chart.Field N},
    Region L r β → r < 1 → Reversed Y → ‖Y‖ ≤ 1 → Controlled r β K (centeredScore β Y)

theorem scores : ∃ K, Scores K := by
  obtain ⟨A,hA⟩ := phase_bound
  obtain ⟨B,hB⟩ := tile_bound
  let K := max A (columnFactor B)
  have h₁ : A ≤ K := le_max_left _ _
  have h₂ : columnFactor B ≤ K := le_max_right _ _
  have h : PhaseBound K := by
    refine ⟨hA.one.trans h₁,?_⟩
    intro N u X β hb hx hu
    exact (hA.through hb hx hu).mono
      (mul_le_mul_of_nonneg_right h₁ (budget_pos hb u).le) le_rfl
  refine ⟨K,h,?_⟩
  intro N c L r β Y R hr ho hy
  refine ⟨h.pos,R.centered_smooth hr Y,centeredScore_odd ho β,?_,?_⟩
  · intro u hu
    rw [mem_closedBall,dist_zero_right] at hu
    exact h.first R.beta.le (hu.trans hr.le) hy
  intro u hu
  simp only [Brascamp.Mesh.cost,R.partial_centered hr hu,one_mul]
  exact (R.column hB hy hu).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ R.beta.le)
      (budget_pos R.beta.le u).le)

theorem Scores.exponential (h : Scores K) (R : Region L r β) (hr : r < 1)
    (ho : Reversed Y) (hy : ‖Y‖ ≤ 1) :
    avg r β (fuel K β (centeredScore β Y)) ≤ fuelBound :=
  (h.controlled R hr ho hy).moment R

theorem Scores.uniform (h : Scores K) (T : Setup c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ+} {β : ℝ}, Band C N β → 1 ≤ β ∧
      ∀ {Y : Chart.Field N}, Reversed Y → ‖Y‖ ≤ 1 →
        avg T.r β (cover K β T.a (centeredScore β Y)) ≤ fuelBound + 1 := by
  obtain ⟨C,hC,hb⟩ := shade_band T.pos
  refine ⟨C,hC,?_⟩
  intro N β he
  have R := T.region (hb he).1
  exact ⟨R.cold,fun {_} ho hy => (h.controlled R T.fit.lt_one ho hy).cover_bound R T.pos
    (hb he).2⟩

end ChargeLimit.BoxLaw
