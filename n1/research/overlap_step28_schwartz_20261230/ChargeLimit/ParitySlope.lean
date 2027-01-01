import ChargeLimit.ParityColor
import ChargeLimit.FourthProfile

/-! A directional mean-value point between the vacuum and the actual stationary field, retaining its color. -/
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

lemma action_first (c : SU2 → ℝ) (X Y : Chart.Field N) :
    fderiv ℝ (action c 0) X Y = 4 * fderiv ℝ wilson X Y := by
  have he : action (N:=N) c 0 = (fun Z => 4 * wilson Z) := funext fun Z => Chart.classical c Z
  rw [he,fderiv_const_mul ((ordinary X).differentiableAt (by norm_num)),smul_apply,smul_eq_mul]

lemma lift_stationary (L : Bounds c) (ha : ‖A‖ ≤ L.margin)
    (hz : Free Z) : fderiv ℝ wilson (L.lift 0 A) Z = 0 := by
  have hh := Chart.grad_eq_zero.mp (L.critical L.zero_le ha) Z hz
  rw [action_first] at hh
  linarith only [hh]

lemma unit_reverse (x : Index N) (hj : j₀ ≠ x.2) :
    (turns N).act (some j₀) (Chart.unit x) = -Chart.unit x := by
  funext y
  change Laplace.Probe.flip (some j₀) y.2 (Chart.unit x y) = -Chart.unit x y
  by_cases h : x = y
  · subst y
    simp [Laplace.Probe.flip,hj]
  simp [Laplace.Probe.flip,Chart.unit,h]

lemma other_color (a : Fin 3) : ∃ j : Fin 3, j ≠ 2 ∧ j ≠ a := by
  by_cases h : 0 = a
  · exact ⟨1,by decide,by rw [← h]; decide⟩
  exact ⟨0,by decide,h⟩

lemma Monochrome.even_hessian (hx : Monochrome X) (hy : Monochrome Y) (x : Index N) :
    hessian wilson (-X) Y (Chart.unit x) = hessian wilson X Y (Chart.unit x) := by
  obtain ⟨j,hj,hi⟩ := other_color x.2
  have he := inv_second (some j) X Y (Chart.unit x)
  rw [hx.reverse hj,hy.reverse hj,unit_reverse x hi,map_neg,map_neg,neg_apply,neg_neg] at he
  exact he

lemma Monochrome.intermediate (hx : Monochrome X)
    (he : fderiv ℝ wilson X Y = 0) :
    ∃ W : Chart.Field N, ‖W‖ ≤ ‖X‖ ∧ Monochrome W ∧ hessian wilson W X Y = 0 := by
  obtain ⟨t,ht,hh⟩ := Bounds.mvt (f:=fun t => fderiv ℝ wilson (line 0 X t) Y)
    (g:=fun t => hessian wilson (line 0 X t) X Y)
    (fun t _ => Chart.second (ordinary _) Y)
  rw [Chart.start,show line 0 X 1 = X by simp [line],wilson_stationary,sub_zero,he,line,zero_add] at hh
  refine ⟨t • X,?_,hx.scale t,hh.symm⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le

end ChargeLimit.BoxLaw
