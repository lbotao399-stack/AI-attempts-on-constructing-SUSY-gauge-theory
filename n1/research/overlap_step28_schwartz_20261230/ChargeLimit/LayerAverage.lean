import ChargeLimit.LayerForm

/-! Integration of a pointwise remainder and the exact evaluation of the vacuum normalization. -/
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

lemma Region.integrate_bound (R : Region L r β) (hf : IntegrableOn F (domain _ r))
    (hg : Regular r G) (he : ∀ u ∈ closedBall 0 r, |F u| ≤ C * (density (potential β) u * G u)) :
    |(∫ u in domain _ r, F u) / total r (potential (N:=N) β)| ≤ C * avg r β G := by
  have ht := (R.law N).positive R.pos
  rw [abs_div,abs_of_pos ht,avg,mean,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ ht.le
  rw [moment,← integral_const_mul,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on hf.norm ((hg.weighted (R.law N) R.pos).const_mul C)
      (measurable_domain _ _) ?_)
  exact fun u hu => he u (Brascamp.Mesh.radius R.pos hu)

lemma Setup.surface_zero (T : Setup c) (hb : 1 ≤ β) (hs : risk N β T.a ≤ 1/2) :
    1/2 ≤ surface T.r β c (0:Chart.Field N) := by
  rw [surface_eq T.fit.pos T.fit.le_one,← mass_ratio]
  exact T.retained hb hs

lemma surface_taylor (hc : IsCutoff c) (hr : 0 < r) (β t : ℝ) (ho : Reversed Y) :
    (∫ u in domain (I N) r, (layer β c u (t • Y) + layer β c u (-(t • Y)) -
        2*layer β c u 0 - hessian (layer β c u) 0 Y Y * t^2)) /
      total r (potential (N:=N) β) =
        2 * (surface r β c (t • Y) - surface r β c (0:Chart.Field N)) -
          curvature r β c N Y Y * t^2 := by
  have hi := (layer_int hc hr β (t • Y)).add (layer_int hc hr β (-(t • Y)))
  have hj := (layer_int hc hr β (0:Chart.Field N)).const_mul 2
  have hk := (curvature_int hc hr β Y Y).mul_const (t^2)
  have h₁ := integral_sub (hi.sub hj) hk
  have h₂ := integral_sub hi hj
  simp only [Pi.sub_apply,Pi.add_apply] at h₁ h₂
  rw [h₁,h₂,
    integral_add (layer_int hc hr β (t • Y)) (layer_int hc hr β (-(t • Y))),
    integral_const_mul,integral_mul_const,curvature_eq hc hr]
  have he := surface_even hc hr β (ho.scale t)
  unfold surface at he ⊢
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

end ChargeLimit.BoxLaw
