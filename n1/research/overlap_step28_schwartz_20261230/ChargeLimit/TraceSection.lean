import ChargeLimit.TraceLayer

/-! A uniform logarithmic expansion at the true classical lift for every bounded probe in the fixed color. -/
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

def leading (r β : ℝ) (c : SU2 → ℝ) (A : Tree.Links N) :=
  layerForm r β c N (extension N A) (extension N A)

theorem Setup.along (T : Setup c) :
    ∃ C δ B : ℝ, 0 < C ∧ 0 < δ ∧ 0 < B ∧
    ∀ {N : ℕ+} {β : ℝ}, Band C N β → 1 ≤ β ∧
    ∀ {A : Tree.Links N} {t : ℝ}, Polarized A → ‖A‖ ≤ 1 → t ≠ 0 → |t| * BoxLaw.area N ≤ δ →
      let X := T.L.lift 0 (t • A)
      1/2 ≤ surface T.r β c X / surface T.r β c (0:Chart.Field N) ∧
      |layerLog T.r β c X - leading T.r β c A * t^2| ≤ B * BoxLaw.area N^4 * t^4 := by
  obtain ⟨C,δ,B,hC,hδ,hB,h⟩ := T.expansion
  obtain ⟨a,D,ha,hD,hg⟩ := cubic_section T.L
  have hk := stretch_pos T.L
  refine ⟨C,min a (δ/stretch T.L),_,hC,lt_min ha (div_pos hδ hk),traceFactor_pos hB hk hD,?_⟩
  intro N β hb
  obtain ⟨hp,he⟩ := h hb
  refine ⟨hp,?_⟩
  intro A t ho hu ht hs
  obtain ⟨hc,hd⟩ := le_min_iff.mp hs
  have hn := link_unit hu t
  obtain ⟨hx,hy,hf,hj,hm⟩ := hg (ho.scale t) (hn.trans (in_range hc))
  rw [map_smul] at hy hj hm
  have hv := mul_le_mul_of_nonneg_left hn hk.le
  exact he.along hB hx.reversed hy.reversed ht hk hD (hf.trans hv) (hj.trans hv)
    (hm.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 3) hD.le)) hd

end ChargeLimit.BoxLaw
