import ChargeLimit.SealForm

/-! A period-independent sup-norm ball of coarse fields and a quantitative bound on their optimal translations. -/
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
open Force (chord)
open Haar (Links law Edge)
open TreeHaar (fill Free)
variable {U : GaugeField (N*2)} {V : GaugeField N} {A : Tree.Links N}
  {G : Links (Free N)} {η : ℝ}

lemma project_bound (X : Chart.Field N) : ‖project N X‖ ≤ ‖X‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm X (idx N i)

lemma Fit.small_links (J : Fit η r) : ∃ b : ℝ, 0 < b ∧
    ∀ {N : ℕ+} {A : Tree.Links N}, ‖A‖ < b → SmallLinks η (Tree.lift A 1) := by
  have hc := Gibbs.continuous_chord.comp Chart.Coordinates.link_continuous
  have ht : chord (Chart.link 0) < η := by rw [Chart.link_zero,Forest.su.unit]; exact J.scale
  obtain ⟨b,hb,h⟩ := Metric.mem_nhds_iff.mp (hc.continuousAt.eventually (gt_mem_nhds ht))
  refine ⟨b,hb,?_⟩
  intro N A ha e
  exact le_of_lt (h (show Chart.Coordinates.vector A e ∈ ball 0 b from
    mem_ball.mpr (by rw [dist_zero_right]; exact (Chart.Coordinates.vector_bound A e).trans_lt ha)))

lemma Fit.width (J : Fit η r) (h : Profile η c) (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {N : ℕ+} {A : Tree.Links N}, ‖A‖ < δ →
      ‖extension N A‖ < a ∧ ‖project N (extension N A)‖ ≤ r/2 ∧
        SmallLinks η (Tree.lift A 1) := by
  obtain ⟨b,hb,hb'⟩ := J.small_links
  obtain ⟨L⟩ := Chart.bounds h.valid
  have hk := add_pos one_pos L.K_pos
  refine ⟨min b (min a (r/2)/(1+L.K)),lt_min hb (div_pos (lt_min ha (half_pos J.pos)) hk),?_⟩
  intro N A hA
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hA
  have he : ‖extension N A‖ < min a (r/2) :=
    (Chart.Bounds.Modulus.opt_small L A).trans_lt ((lt_div_iff₀' hk).mp h2)
  obtain ⟨hs,ht⟩ := lt_min_iff.mp he
  exact ⟨hs,(project_bound _).trans ht.le,hb' h1⟩

end ChargeLimit.BoxLaw
