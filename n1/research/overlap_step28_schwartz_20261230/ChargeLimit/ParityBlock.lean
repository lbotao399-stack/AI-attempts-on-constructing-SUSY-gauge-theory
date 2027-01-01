import ChargeLimit.ParitySlope
import ChargeLimit.ParityTile
import ChargeLimit.ParityLift

/-! Testing the flat Euler equation on each free unit vector yields a cubic residual in maximum norm. -/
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

theorem TileBound.cubic_column (m : TileBound M) (hx : ‖X‖ ≤ 1)
    (h : Monochrome X) (i : I N)
    (he : fderiv ℝ wilson X (Chart.unit (idx N i)) = 0) :
    |hessian wilson 0 X (Chart.unit (idx N i))| ≤ 6*M*‖X‖^3 := by
  obtain ⟨W,hw,hw',hh⟩ := h.intermediate he
  have hd := m.column_drift (hw.trans hx) X i
  rw [hw'.even_hessian h,hh,zero_add,zero_sub,abs_neg,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)] at hd
  have hm := m.pos
  have hq := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw 2)
    (by positivity : 0 ≤ M*‖X‖)
  linarith only [hd,hq]

theorem TileBound.cubic_block (m : TileBound M) (L : Bounds c)
    (ha : ‖A‖ ≤ L.margin) (h : Polarized A) (hx : ‖L.lift 0 A‖ ≤ 1) :
    ‖Chart.block c 0 0 (L.lift 0 A)‖ ≤ 24*M*‖L.lift 0 A‖^3 := by
  have hm := m.pos
  have h₀ : 0 ≤ 24*M*‖L.lift 0 A‖^3 := by positivity
  refine (pi_norm_le_iff_of_nonneg h₀).mpr fun x => ?_
  rw [Chart.block_apply,Chart.mask_apply]
  split
  · rwa [norm_zero]
  next hn =>
    obtain ⟨i,rfl⟩ := FreeHessian.complete _ hn
    have hz : ‖(0:Chart.Field N)‖ ≤ radius L := by simpa using (radius_pos L).le
    have hh := m.cubic_column hx (h.lift L ha) i (lift_stationary L ha (FreeHessian.unit_free i))
    rw [Chart.coords,wilson_hess L hz,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith only [hh]

theorem TileBound.cubic_lift (m : TileBound M) (L : Bounds c)
    (ha : ‖A‖ ≤ L.margin) (h : Polarized A) (hx : ‖L.lift 0 A‖ ≤ 1) :
    ‖L.lift 0 A - extension N A‖ ≤ L.total * (24*M*‖L.lift 0 A‖^3) := by
  have hf : Free (L.lift 0 A - extension N A) :=
    (L.fiber L.zero_le ha).sub (Chart.optimum_mem A)
  have he : Chart.block c 0 0 (extension N A) = 0 := by
    have hh := L.response_eq L.zero_le L.origin (seed N A)
    rw [L.identify] at hh
    exact hh
  have h₁ := L.left L.zero_le L.origin hf
  rw [map_sub,he,sub_zero] at h₁
  rw [← h₁]
  exact (L.bound L.zero_le L.origin _).trans
    (mul_le_mul_of_nonneg_left (m.cubic_block L ha h hx) L.total_pos.le)

end ChargeLimit.BoxLaw
