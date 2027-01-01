import ChargeLimit.ParityCompare

/-! Transfer the expansion along a nonlinear curve tangent to a prescribed linear trial field. -/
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

def traceFactor (B K D : ℝ) := B*K^4 + B*((2*K+D)^2/2)

lemma traceFactor_pos (hb : 0 < B) (hk : 0 < K) (hd : 0 < D) :
    0 < traceFactor B K D := by unfold traceFactor; positivity

lemma Expansion.along (h : Expansion r β c N δ B) (hb : 0 < B) (ho : Reversed X)
    (hp : Reversed (t • Y)) (ht : t ≠ 0) (hk : 0 < K) (hd : 0 < D)
    (hx : ‖X‖ ≤ K*|t|) (hy : ‖t • Y‖ ≤ K*|t|) (he : ‖X - t • Y‖ ≤ D*|t|^3)
    (ha : |t| * area N ≤ δ/K) :
    1/2 ≤ surface r β c X / surface r β c (0:Chart.Field N) ∧
    |layerLog r β c X - layerForm r β c N Y Y * t^2| ≤
      traceFactor B K D * area N^4 * t^4 := by
  have hp' := abs_pos.mpr ht
  have hw := h.compare ho hp hp' hk hd hx hy he
  rw [bilinear_scale] at hw
  have ha' := (le_div_iff₀' hk).mp ha
  rw [← mul_assoc] at ha'
  obtain ⟨hf,hg⟩ := h.approximate ho (mul_pos hk hp') hx ha'
  refine ⟨hf,(abs_sub_le _ _ _).trans ((add_le_add hg hw).trans ?_)⟩
  have h₂ : area N^2 ≤ area N^4 := pow_le_pow_right₀ (area_one N) (by decide)
  have hs : |t|^4 = t^4 := Even.pow_abs (by decide : Even 4) t
  rw [mul_pow,hs]
  unfold traceFactor
  calc
    _ ≤ B * area N^4 * (K^4 * t^4) + B * area N^4 * ((2*K+D)^2/2) * t^4 := by gcongr
    _ = _ := by ring

lemma link_unit (ha : ‖A‖ ≤ 1) (t : ℝ) : ‖t • A‖ ≤ |t| := by
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) ha

lemma in_range (ht : |t| * area N ≤ a) : |t| ≤ a :=
  (le_mul_of_one_le_right (abs_nonneg t) (area_one N)).trans ht

end ChargeLimit.BoxLaw
