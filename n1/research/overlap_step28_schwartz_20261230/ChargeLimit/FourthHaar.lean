import ChargeLimit.FourthRules
import ChargeLimit.FourthAngle

/-! Summing the translated logarithmic Haar factors costs one power of volume at each fixed derivative order. -/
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

lemma bulk_eq (N : ℕ+) : bulk N = 270 * area N^2 := by rw [area_sq,bulk]

lemma middle_norm (Y : Chart.Field N) (e : TreeHaar.Free N) :
    ‖Y (mid e)‖ ≤ ‖Y‖ := norm_le_pi_norm Y (mid e)

lemma angle_read (g : ℝ → ℝ) (e : TreeHaar.Free N)
    (h : Through m g (X (mid e)) M 1) :
    Through m (fun Y => g (Y (mid e))) X M 1 := by
  let T : Chart.Field N →L[ℝ] ℝ := ContinuousLinearMap.proj (mid e)
  have ht : ‖T‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro Y
    rw [one_mul]
    exact middle_norm Y e
  exact Through.read ht (g:=g) h

theorem haar_bound (m : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {N : ℕ+} {u : Flat N} {X : Chart.Field N},
      ‖X‖ ≤ 1 → ‖u‖ ≤ 1 →
        Through m (fun Z => haarCost (Z + embed N u)) X (M * area N ^ 2) 1 := by
  obtain ⟨C,hC,hh⟩ := translate_bound m angleCost_smooth
  refine ⟨270*C,by linarith,?_⟩
  intro N u X hx hu
  let g (e : TreeHaar.Free N) (Y : Chart.Field N) := angleCost ((Y+embed N u) (mid e))
  have hg (e : TreeHaar.Free N) : Through m (g e) X C 1 := by
    exact angle_read (X:=X) (fun z => angleCost (z+embed N u (mid e))) e
      (hh _ ((middle_norm _ e).trans hx) _ ((middle_norm _ e).trans ((embed_norm u).trans hu)))
  have hs := Through.sum Finset.univ (u:=g) (w:=fun _ => C) fun e _ => hg e
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at hs
  refine hs.mono ((mul_le_mul_of_nonneg_right (bulk_free N) (zero_le_one.trans hC)).trans_eq ?_) le_rfl
  rw [bulk_eq]
  ring

end ChargeLimit.BoxLaw
