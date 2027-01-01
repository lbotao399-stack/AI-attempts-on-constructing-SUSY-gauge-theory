import ChargeLimit.ParityScale

/-! Polarization transfers the bounded quadratic form to two nearby reversed fields with no derivatives of the optimizer. -/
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

lemma balance_pair (H : Bilinear N) (X Y : Chart.Field N) (s : ℝ) :
    let U := s • (X+Y)
    let V := X-Y
    H (U+V) (U+V) - H (U-V) (U-V) = (4*s) * (H X X - H Y Y) := by
  simp only [map_add,map_sub,map_smul,add_apply,sub_apply,smul_apply,smul_eq_mul]
  ring

lemma Expansion.compare (h : Expansion r β c N δ B) (ho : Reversed X) (hp : Reversed Y)
    (ht : 0 < s) (hk : 0 < K) (hc : 0 < C) (hx : ‖X‖ ≤ K*s) (hy : ‖Y‖ ≤ K*s)
    (hd : ‖X-Y‖ ≤ C*s^3) :
    |layerForm r β c N X X - layerForm r β c N Y Y| ≤
      B * area N^2 * ((2*K+C)^2/2) * s^4 := by
  let U := s^2 • (X+Y)
  let V := X-Y
  have hu : Reversed U := (ho.add hp).scale _
  have hv : Reversed V := ho.sub hp
  have hw : ‖U‖ ≤ s^2*(K*s+K*s) := by
    rw [show U = s^2 • (X+Y) from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg s)]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hx hy)) (sq_nonneg _)
  have hf : ‖U‖ + ‖V‖ ≤ (2*K+C)*s^3 := (add_le_add hw hd).trans_eq (by ring)
  have he : 0 < (2*K+C)*s^3 := by positivity
  let H := layerForm r β c N
  have HH := (abs_sub (H (U+V) (U+V)) (H (U-V) (U-V))).trans
    (add_le_add (h.scaled (hu.add hv) he ((norm_add_le _ _).trans hf))
      (h.scaled (hu.sub hv) he ((norm_sub_le _ _).trans hf)))
  have heq : H (U+V) (U+V) - H (U-V) (U-V) = (4*s^2) * (H X X - H Y Y) :=
    balance_pair H X Y (s^2)
  rw [heq,abs_mul,abs_of_pos (by positivity : 0 < 4*s^2)] at HH
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*s^2)
  exact HH.trans_eq (by ring)

end ChargeLimit.BoxLaw
