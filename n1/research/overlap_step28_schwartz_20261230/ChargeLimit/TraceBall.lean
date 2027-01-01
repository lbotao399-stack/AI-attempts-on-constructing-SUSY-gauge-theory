import ChargeLimit.TracePhysical
import ChargeLimit.TraceMinimum

/-! Physical normalization throughout one volume-independent small-mass ball. -/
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
open Chart (Fiber Free seed sq)
variable {A : Tree.Links N} {j₀ : Fin 3}
open Laplace.Probe (normalized normMass lnRate ln_eq)
open Fluctuation (rateShift shift)

theorem Setup.normalized_ball (T : Setup c) :
    ∃ d : ℝ, 0 < d ∧ ∀ {N : ℕ+} {A : Tree.Links N} {β : ℝ},
      1 ≤ β → Forest.mass A < d →
      normalized β c (Tree.lift A 1) =
        surface T.r β c (T.L.lift 0 A) / surface T.r β c (0:Chart.Field N) := by
  obtain ⟨b,hb,hg⟩ := T.fit.small_links
  have hk := stretch_pos T.L
  obtain ⟨d,hd,h⟩ := exact_ball T.L (lt_min T.L.margin_pos
    (lt_min hb (div_pos (half_pos T.fit.pos) hk)))
  refine ⟨d,hd,?_⟩
  intro N A β hp hA
  obtain ⟨ha,he⟩ := h A hA
  obtain ⟨hc,ha'⟩ := lt_min_iff.mp ha
  obtain ⟨hf,hh⟩ := lt_min_iff.mp ha'
  have hm := (T.L.lift_small T.L.zero_le hc.le).trans ((le_div_iff₀' hk).mp hh.le)
  rw [Bounds.reduced,Chart.classical,Tree.wilson] at he
  exact T.normalize hp (T.L.fiber T.L.zero_le hc.le) hm
    (fun _ => lift_stationary T.L hc.le) (hg hf) he

theorem Setup.normalized_ray (T : Setup c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {N : ℕ+} {A : Tree.Links N} {β t : ℝ},
      1 ≤ β → Forest.mass A ≤ BoxLaw.area N^2 → |t| * BoxLaw.area N ≤ δ →
      normalized β c (Tree.lift A t) =
        surface T.r β c (T.L.lift 0 (t • A)) / surface T.r β c (0:Chart.Field N) := by
  obtain ⟨d,hd,h⟩ := T.normalized_ball
  refine ⟨Real.sqrt d / 2,half_pos (Real.sqrt_pos.mpr hd),?_⟩
  intro N A β t hb hm ht
  rw [← Gibbs.ray]
  exact h hb (on_ball hm hd ht)

end ChargeLimit.BoxLaw
