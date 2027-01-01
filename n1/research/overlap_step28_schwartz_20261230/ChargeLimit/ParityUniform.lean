import ChargeLimit.ParityBlock

/-! Third-order accuracy of the optimal section on the Abelian subspace, without a volume factor. -/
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

def stretch (L : Bounds c) := 1 + L.K

lemma stretch_one (L : Bounds c) : 1 ≤ stretch L := le_add_of_nonneg_right L.K_pos.le
lemma stretch_pos (L : Bounds c) : 0 < stretch L := add_pos one_pos L.K_pos

theorem cubic_section (L : Bounds c) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ {N : ℕ+} {A : Tree.Links N},
      Polarized A → ‖A‖ ≤ a →
        Monochrome (L.lift 0 A) ∧ Monochrome (extension N A) ∧
        ‖L.lift 0 A‖ ≤ stretch L * ‖A‖ ∧ ‖extension N A‖ ≤ stretch L * ‖A‖ ∧
        ‖L.lift 0 A - extension N A‖ ≤ C * ‖A‖^3 := by
  obtain ⟨M,m⟩ := tile_bound
  have hm := m.pos
  have hs := stretch_pos L
  have hp := L.total_pos
  refine ⟨min L.margin (1/stretch L),L.total * (24*M*stretch L^3),
    lt_min L.margin_pos (by positivity),by positivity,?_⟩
  intro N A ho ha
  obtain ⟨hc,hd⟩ := le_min_iff.mp ha
  have hx : ‖L.lift 0 A‖ ≤ stretch L * ‖A‖ := L.lift_small L.zero_le hc
  have h1 := hx.trans ((le_div_iff₀' hs).mp hd)
  refine ⟨ho.lift L hc,ho.extension L,hx,extension_bound L A,(m.cubic_lift L hc ho h1).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hx 3) (by positivity : 0 ≤ 24*M)) hp.le).trans_eq ?_
  ring

end ChargeLimit.BoxLaw
